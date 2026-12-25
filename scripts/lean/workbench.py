#!/usr/bin/env python3
"""Windows ↔ WSL 的 Lean 工作台。

只维护一个 WSL 工程副本（~/WorkSpace/lean4/Minimal-Order-Functional-Observers）。
Windows 工作区是源码的权威副本；WSL 副本既用于 `lake build` 快速验证，也用于
`leanblueprint web`。副本的 `.lake` 指向共享构建缓存 ~/q1-lake。

主要命令:
    python scripts/lean/workbench.py status
    python scripts/lean/workbench.py sync
    python scripts/lean/workbench.py check [--target TARGET ...] [--only FILE]
    python scripts/lean/workbench.py web
    python scripts/lean/workbench.py push [--force]
    python scripts/lean/workbench.py pull [--force]
    python scripts/lean/workbench.py clean-git

同步规则：
- 源码/文档/脚本按 Windows 的非忽略文件集镜像到 WSL；
- WSL 中只有蓝图生成物（blueprint/web、blueprint/print、blueprint/src/*.paux）
  可以由 `web` 命令或手动命令产生并回传到 Windows；
- 同步时让 WSL 的分支、HEAD、工作树和暂存区与 Windows 保持一致；不同提交上
  的 WSL 生成物不会回传。
- 该命令可在 Windows 上直接运行（自动转交 WSL 中的 python3）。
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
VIEW = Path.home() / "WorkSpace" / "lean4" / "Minimal-Order-Functional-Observers"
LAKE_CACHE = Path.home() / "q1-lake"
GENERATED_DIRS = ("blueprint/web", "blueprint/print")
GENERATED_FILES = (
    "blueprint/lean_decls",
    "blueprint/src/web.paux",
    "blueprint/src/print.paux",
)
LOG_DIR = ROOT / ".verify"
VIEW_LABEL = "~/WorkSpace/lean4/Minimal-Order-Functional-Observers"


# ---------------------------------------------------------------------------
# 入口 / 小工具


def is_wsl() -> bool:
    """当前进程是否在 WSL 中运行（真实 Linux 环境则返回 False）。"""
    if os.environ.get("WSL_DISTRO_NAME"):
        return True
    try:
        return "microsoft" in Path("/proc/version").read_text(
            encoding="utf-8", errors="ignore").lower()
    except OSError:
        return False


def windows_path_to_wsl(path: Path) -> str:
    """把 `C:\\a\\b` 转成 WSL 可使用的 `/mnt/c/a/b`。"""
    s = str(path.resolve())
    drive, rest = os.path.splitdrive(s)
    if not drive or len(drive) < 2 or os.name != "nt":
        raise SystemExit(f"无法转换 Windows 路径: {s}")
    rest = rest.replace("\\", "/").lstrip("/")
    return f"/mnt/{drive[0].lower()}/{rest}"


def ensure_wsl_entry(argv: list[str]) -> None:
    """在 Windows 上调用时，转交给 WSL 的 python3；在 WSL 中直接继续。"""
    if os.name != "nt":
        if not str(ROOT).startswith("/mnt/"):
            raise SystemExit(
                f"请从 Windows 仓库（WSL 路径 /mnt/...）运行工作台，而不是从 WSL 副本运行: {ROOT}")
        return
    exe = shutil.which("wsl.exe") or "wsl.exe"
    script = windows_path_to_wsl(ROOT / "scripts" / "lean" / "workbench.py")
    env = os.environ.copy()
    env["WSL_UTF8"] = "1"
    # 在 WSL 中，脚本所在的 /mnt 仓库就是 ROOT；$HOME 是 WSL 用户目录。
    raise SystemExit(subprocess.call([exe, "-e", "python3", script, *argv], env=env))


def say(text: str = "") -> None:
    """立即刷新输出，避免子进程或缓冲导致日志顺序混乱。"""
    print(text, flush=True)


def git(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
    """在指定仓库运行 Git。

    这里显式带 `core.autocrlf=true`：Windows 工作树的 Git 索引按该设置建立，
    从 WSL 读取 `/mnt/c` 上的仓库时如果不带这个选项，会把整棵工作树误报为修改。
    """
    return subprocess.run(
        ["git", "-C", str(repo), "-c", "core.quotepath=false", "-c",
         "core.autocrlf=true", *args],
        text=True, encoding="utf-8", errors="replace", stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )


def git_out(repo: Path, *args: str) -> str:
    """运行 Git 并返回标准输出；失败时返回空串（需要失败即报错时用 git_check）。"""
    p = git(repo, *args)
    return p.stdout.strip() if p.returncode == 0 else ""


def git_check(repo: Path, *args: str) -> str:
    """运行 Git，失败时带仓库和完整错误信息抛出 SystemExit。"""
    p = git(repo, *args)
    if p.returncode != 0:
        raise SystemExit(f"git {' '.join(args)} 失败 ({repo}):\n{(p.stdout + p.stderr).strip()[:1600]}")
    return p.stdout.strip()


def repo_head(repo: Path) -> tuple[str, str]:
    """返回仓库的完整 HEAD 提交号和当前分支名（detached 时分支名为空）。"""
    return git_out(repo, "rev-parse", "HEAD"), git_out(repo, "branch", "--show-current")


def status_paths(repo: Path) -> list[str]:
    """返回 git status 涉及的路径（重命名取新路径；含未跟踪的非忽略文件）。

    使用 `--porcelain=v1 -z`，路径中即使有空格或中文也不会被 Git 引号转义。
    返回值只用于比较/冲突检查，不区分 staged 与 unstaged；完整的差异由
    `workbench status` 另行显示。
    """
    p = subprocess.run(
        ["git", "-C", str(repo), "-c", "core.quotepath=false", "-c",
         "core.autocrlf=true", "status", "--porcelain=v1", "-z",
         "--untracked-files=all"],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    text = p.stdout.decode("utf-8", errors="replace")
    parts = text.split("\0")
    paths: list[str] = []
    i = 0
    while i < len(parts):
        entry = parts[i]
        i += 1
        if not entry:
            continue
        code = entry[:2]
        if len(entry) < 4:
            continue
        path = entry[3:]
        if code and code[0] in "RC":
            i += 1  # 原路径
        paths.append(path)
    return paths


def worktree_files(repo: Path) -> set[str]:
    """当前工作树中实际存在的非忽略文件：已跟踪文件 + 未跟踪非忽略文件。

    被 `git ls-files` 登记但已被删除的跟踪文件用 `is_file()` 过滤掉，这样
    `push_tree` 才能正确删除 WSL 副本中的对应文件。
    """
    p = subprocess.run(
        ["git", "-C", str(repo), "ls-files", "-z", "-co", "--exclude-standard"],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    files: set[str] = set()
    for raw in p.stdout.split(b"\0"):
        if not raw:
            continue
        rel = raw.decode("utf-8", errors="surrogateescape")
        if (repo / rel).is_file() or (repo / rel).is_symlink():
            files.add(rel)
    return files


def is_generated(rel: str) -> bool:
    """判断路径是否属于允许由 WSL 回传 Windows 的 leanblueprint 生成物。"""
    rel = rel.replace("\\", "/")
    if rel in GENERATED_FILES:
        return True
    return any(rel == d or rel.startswith(d + "/") for d in GENERATED_DIRS)


def generated_changes(repo: Path) -> list[str]:
    """仓库中尚未提交的生成物路径（只看路径集合）。"""
    return sorted(p for p in set(status_paths(repo)) if is_generated(p))


def file_bytes(path: Path) -> bytes | None:
    """读取文件内容用于相等比较；不存在或不可读时返回 None。"""
    try:
        return path.read_bytes()
    except (FileNotFoundError, IsADirectoryError, OSError):
        return None


# ---------------------------------------------------------------------------
# WSL 工程副本与缓存


def prepare_view() -> None:
    """确保 WSL 副本存在，并把它的 `.lake` 接到共享缓存。

    副本缺失时从 Windows 仓库 clone（只带已提交历史）；未提交的源码改动随后由
    `sync`/`push` 拷贝。若 `.lake` 是旧式的普通目录则不自动删除，保留给用户用
    `setup --replace-lake` 迁移，避免无声破坏旧缓存。
    """
    if not (VIEW / ".git").exists():
        VIEW.parent.mkdir(parents=True, exist_ok=True)
        if VIEW.exists() and any(VIEW.iterdir()):
            raise SystemExit(f"WSL 副本目录已存在但不是 git 仓库: {VIEW}")
        subprocess.run(["git", "clone", str(ROOT), str(VIEW)], check=True)
        say(f"已创建 WSL 副本: {VIEW}")
    lake = VIEW / ".lake"
    if not lake.exists() and not lake.is_symlink():
        lake.symlink_to(LAKE_CACHE, target_is_directory=True)
        say(f"已连接共享缓存: {VIEW}/.lake -> {LAKE_CACHE}")


def setup(replace_lake: bool = False) -> None:
    """配置 WSL 副本（可选迁移旧的本地 `.lake` 目录）。"""
    prepare_view()
    lake = VIEW / ".lake"
    if replace_lake and lake.exists() and not lake.is_symlink():
        backup = Path.home() / f"q1-lake-view-old-{int(time.time())}"
        shutil.move(str(lake), str(backup))
        say(f"旧 WSL 缓存已移出: {backup}")
    if not lake.exists() and not lake.is_symlink():
        lake.symlink_to(LAKE_CACHE, target_is_directory=True)
        say(f"已连接共享缓存: {VIEW}/.lake -> {LAKE_CACHE}")
    elif lake.is_symlink():
        say(f"共享缓存: {VIEW}/.lake -> {os.readlink(lake)}")
    else:
        say(f"注意: {VIEW}/.lake 不是共享缓存；可运行 setup --replace-lake 迁移。")
    show_status()


# ---------------------------------------------------------------------------
# 生成物回传 / 源码镜像


def pull_generated(force: bool = False) -> list[str]:
    """把 WSL 中的蓝图生成物回传到 Windows；只在相同提交上才允许。

    返回实际回传的路径列表。若 Windows 对同一路径也有不同的未提交改动则拒绝，
    除非 `force=True`；生成物内容两边相同时不重复拷贝。
    """
    prepare_view()
    whead, wbranch = repo_head(ROOT)
    shead, sbranch = repo_head(VIEW)
    if whead != shead:
        raise SystemExit(
            f"WSL 副本在另一个提交上 ({shead[:9]}，Windows 为 {whead[:9]})；"
            "不同提交的 WSL 生成物不会回传。先用 push/sync 对齐提交。")
    changes = generated_changes(VIEW)
    if not changes:
        return []
    wchanges = generated_changes(ROOT)
    if wchanges and not force:
        differences = []
        for rel in sorted(set(changes) | set(wchanges)):
            if file_bytes(ROOT / rel) != file_bytes(VIEW / rel):
                differences.append(rel)
        if differences:
            raise SystemExit(
                "Windows 与 WSL 的蓝图生成物不同，拒绝回传（可用 pull --force 覆盖 Windows）:\n  "
                + "\n  ".join(differences[:20]))
        return []  # 两边已经一致
    for rel in changes:
        src, dst = VIEW / rel, ROOT / rel
        if src.exists() or src.is_symlink():
            dst.parent.mkdir(parents=True, exist_ok=True)
            if src.is_dir():
                if dst.exists():
                    shutil.rmtree(dst)
                shutil.copytree(src, dst, symlinks=True)
            else:
                shutil.copy2(src, dst)
        elif dst.exists() or dst.is_symlink():
            if dst.is_dir():
                shutil.rmtree(dst)
            else:
                dst.unlink()
    say(f"已回传 WSL 生成物到 Windows: {len(changes)} 个路径")
    return changes


def ensure_commit_in_view(commit: str, branch: str) -> None:
    """确保 WSL 副本有 Windows 当前提交；必要时从 Windows 仓库本地 fetch。"""
    if git(VIEW, "cat-file", "-e", commit + "^{commit}").returncode == 0:
        return
    # fetch 从 Windows 仓库本身取回提交（不依赖网络）
    ref = branch or "HEAD"
    p = git(VIEW, "fetch", str(ROOT), ref)
    if p.returncode != 0 or git(VIEW, "cat-file", "-e", commit + "^{commit}").returncode != 0:
        raise SystemExit(f"无法把 Windows 提交 {commit[:9]} 带入 WSL：\n{(p.stdout + p.stderr).strip()[:1200]}")


def mirror_branch_refs(wbranch: str) -> None:
    """让 WSL 的 upstream 配置和远端跟踪引用与 Windows 相同（不联网）。

    `git status --branch` 显示的 `[ahead/behind]` 依赖这些引用；只更新本地
    分支而不更新引用，会留下“分支已同步但显示落后/领先”的假象。
    """
    if not wbranch:
        return
    remote = git_out(ROOT, "config", "--get", f"branch.{wbranch}.remote")
    merge = git_out(ROOT, "config", "--get", f"branch.{wbranch}.merge")
    if not remote or not merge:
        return
    git_check(VIEW, "config", f"branch.{wbranch}.remote", remote)
    git_check(VIEW, "config", f"branch.{wbranch}.merge", merge)
    up_ref = git_out(ROOT, "rev-parse", "--symbolic-full-name", "@{u}")
    if up_ref.startswith("refs/"):
        up_sha = git_out(ROOT, "rev-parse", up_ref)
        if up_sha:
            git(VIEW, "update-ref", up_ref, up_sha)


def push_tree(force: bool = False) -> None:
    """把 Windows 工作树镜像到 WSL，同时让分支/HEAD/索引与 Windows 一致。

    流程：
    1. 检查 WSL 是否有不能丢弃的修改（不同提交或 Windows 没有的路径）；
    2. 从 Windows 本地取回提交并切换/重置到同一分支和 HEAD；
    3. 按 `git ls-files` 的非忽略文件集复制工作树，删除孤立的旧文件；
    4. 同时复制 `.git/index` 与对象库，使 staged/unstaged 状态也相同。
    预存的 `.lake` 符号链接和 `.git` 本身不在 `worktree_files` 中，不会被删。
    """
    prepare_view()
    whead, wbranch = repo_head(ROOT)
    shead, sbranch = repo_head(VIEW)
    schanges = status_paths(VIEW)
    if schanges and not force:
        if whead != shead:
            raise SystemExit(
                f"WSL 副本在另一个提交上且有修改 ({shead[:9]} -> {whead[:9]})；"
                "可用 push --force 丢弃 WSL 旧生成物，或先 pull。")
        # Windows 工作树是源码的权威副本。若同一个路径在 Windows 也有未提交修改，
        # 则以 Windows 为准覆盖 WSL（脚本/文档的下一步编辑正属于这种情形）。
        # 只有 WSL 单独产生、Windows 完全没有对应修改的路径才需要人工处理。
        wchanges = set(status_paths(ROOT))
        conflicts = [p for p in schanges if p not in wchanges]
        if conflicts:
            raise SystemExit(
                "WSL 副本存在 Windows 没有的未同步修改；拒绝覆盖:\n  "
                + "\n  ".join(sorted(conflicts)[:20]))
    if schanges and force:
        git(VIEW, "reset", "--hard", "HEAD")
        git(VIEW, "clean", "-fd")
    ensure_commit_in_view(whead, wbranch)
    if wbranch:
        git_check(VIEW, "checkout", "-B", wbranch, whead)
    else:
        git_check(VIEW, "checkout", "--detach", whead)
    mirror_branch_refs(wbranch)

    wfiles, sfiles = worktree_files(ROOT), worktree_files(VIEW)
    for rel in sorted(sfiles - wfiles):
        target = VIEW / rel
        if target.is_symlink() or target.is_file():
            target.unlink(missing_ok=True)
    for rel in sorted(wfiles):
        src, dst = ROOT / rel, VIEW / rel
        if src.is_dir():
            continue
        dst.parent.mkdir(parents=True, exist_ok=True)
        if src.is_symlink():
            dst.unlink(missing_ok=True)
            dst.symlink_to(os.readlink(src))
        else:
            shutil.copy2(src, dst)

    # 暂存区也一模一样：否则同名工作树的 staged/unstaged 状态会不同。
    # Git 索引可能引用尚未提交的新 blob；把 Windows 的 loose/pack 对象一并带入
    # WSL 对象库，否则复制索引后 WSL 会报 "unable to read <blob>"。
    try:
        wgit = Path(git_out(ROOT, "rev-parse", "--absolute-git-dir"))
        sgit = Path(git_out(VIEW, "rev-parse", "--absolute-git-dir"))
        if (wgit / "objects").is_dir():
            # rsync 能在只读对象文件上完成覆盖；shutil.copy2 会因权限失败。
            subprocess.run(
                ["rsync", "-a", f"{wgit / 'objects'}/", f"{sgit / 'objects'}/"],
                check=True,
            )
            # Windows 对象库可能还留着已经打包的 loose 对象；删掉它们在 WSL 的重复副本，
            # 只保留打包文件和新暂存的 blob，避免每次 sync 都把 WSL .git 撑大。
            git(VIEW, "prune-packed")
        if (wgit / "index").is_file():
            shutil.copyfile(wgit / "index", sgit / "index")
    except (OSError, subprocess.CalledProcessError) as exc:
        say(f"注意: 暂存区或 git 对象未复制: {exc}")

    wstatus, sstatus = status_paths(ROOT), status_paths(VIEW)
    if sorted(wstatus) != sorted(sstatus):
        say("注意: 同步后两边 git status 路径不完全一致（只作提示，不影响构建）")
    say(f"已同步 Windows 工作树 -> WSL: {wbranch or 'detached'} @ {whead[:9]}")


def sync(force: bool = False) -> None:
    """双向同步：先安全回传 WSL 生成物，再执行 Windows → WSL 的工作树镜像。"""
    prepare_view()
    whead, _ = repo_head(ROOT)
    shead, _ = repo_head(VIEW)
    if whead == shead:
        pull_generated(force=force)
        push_tree(force=force)
    else:
        if status_paths(VIEW) and not force:
            raise SystemExit(
                f"WSL 副本在另一个提交上 ({shead[:9]}，Windows 为 {whead[:9]}) 且有修改；"
                "确认这些修改不需要时运行 sync --force。")
        if force:
            # 不同提交的生成物已经过期，直接丢弃。
            push_tree(force=True)
        else:
            push_tree()


# ---------------------------------------------------------------------------
# 构建与日志


ERR_RE = re.compile(
    r"^(?P<file>[^:\s][^:]*):(?P<line>\d+):(?P<col>\d+):\s*(?P<sev>error|warning):\s*(?P<msg>.*)$")
BARE_ERR_RE = re.compile(r"^error:\s*(?P<msg>.*)$")
BARE_WARN_RE = re.compile(r"^warning:\s*(?P<msg>.*)$")


def wsl_env() -> dict[str, str]:
    """构造 WSL 子进程环境：优先使用 elan 与 leanblueprint 的 Python 环境。"""
    env = os.environ.copy()
    env["PATH"] = (
        f"{Path.home()}/tools/miniconda3/bin:{Path.home()}/.elan/bin:"
        f"{env.get('PATH', '')}"
    )
    env.setdefault("LEAN_NUM_THREADS", "3")
    env["WSL_UTF8"] = "1"
    return env


def run_logged(cmd: list[str], cwd: Path, log: Path, timeout: float | None = None) -> tuple[int, str]:
    """运行命令并把 stdout/stderr 同时收进日志；后台线程避免管道满而卡死。"""
    log.parent.mkdir(parents=True, exist_ok=True)
    started = time.time()
    import threading
    lines: list[str] = []
    timed_out = False
    with log.open("w", encoding="utf-8", errors="replace") as fh:
        proc = subprocess.Popen(
            cmd, cwd=str(cwd), env=wsl_env(), stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace",
            bufsize=1,
        )
        assert proc.stdout is not None

        def reader() -> None:
            for line in proc.stdout:
                fh.write(line)
                lines.append(line)
                fh.flush()

        thread = threading.Thread(target=reader, daemon=True)
        thread.start()
        while proc.poll() is None:
            if timeout is not None and time.time() - started > timeout:
                proc.kill()
                timed_out = True
                break
            time.sleep(0.5)
        thread.join(5)
        rc = proc.wait()
        if timed_out:
            lines.append(f"\n[超时] {timeout:.0f}s 内未结束，已中止\n")
            rc = 124
    return rc, "".join(lines)


def summarize_build(text: str) -> dict:
    """从 Lake/Lean 文本日志中提取错误、警告、sorry 与文件位置。"""
    errors, warnings, sorry = [], [], []
    for line in text.splitlines():
        line = line.rstrip()
        m = ERR_RE.match(line)
        if m:
            item = {"file": m.group("file"), "line": int(m.group("line")),
                    "col": int(m.group("col")), "msg": m.group("msg").strip()}
            (errors if m.group("sev") == "error" else warnings).append(item)
            continue
        m = BARE_ERR_RE.match(line)
        if m:
            errors.append({"file": "", "line": 0, "col": 0, "msg": m.group("msg").strip()})
            continue
        m = BARE_WARN_RE.match(line)
        if m:
            warnings.append({"file": "", "line": 0, "col": 0, "msg": m.group("msg").strip()})
        if "uses 'sorry'" in line:
            sorry.append(line.strip())
    return {"errors": errors, "warnings": warnings, "sorry": sorry}


def target_args(args: argparse.Namespace) -> list[str]:
    """把命令行选项转为 `lake` 的子命令参数（build 目标或 `env lean 文件`）。"""
    if args.only:
        rel = args.only.replace("\\", "/")
        if not (VIEW / rel).is_file():
            raise SystemExit(f"WSL 副本中没有这个文件: {rel}")
        return ["env", "lean", rel]
    targets = args.target or ["Q1"]
    for t in targets:
        if not re.fullmatch(r"[A-Za-z0-9_.:]+", t):
            raise SystemExit(f"非法目标: {t}")
    return ["build", *targets]


def command_check(args: argparse.Namespace) -> int:
    """`check` 子命令：同步 → 在 WSL 的共享缓存中 lake build / lake env lean。"""
    if not args.no_sync:
        sync(force=args.force)
    cmd = ["lake", *target_args(args)]
    say(f"WSL: {cmd[0]} {' '.join(cmd[1:])}（{VIEW}）")
    log = LOG_DIR / "build.log"
    started = time.time()
    rc, text = run_logged(cmd, VIEW, log, args.timeout)
    summary = summarize_build(text)
    say(f"用时 {time.time() - started:.1f}s，rc={rc}，"
        f"error={len(summary['errors'])}，warning={len(summary['warnings'])}，"
        f"sorry={len(summary['sorry'])}")
    for e in summary["errors"][:15]:
        loc = f"{e['file']}:{e['line']}:{e['col']}" if e["file"] else "(lake)"
        say(f"  错误 {loc}  {e['msg']}")
    if summary["sorry"]:
        say("  注意：有 sorry 声明，证明尚未完成")
    summary.update({"rc": rc, "target": cmd[-1], "log": str(log)})
    LOG_DIR.mkdir(parents=True, exist_ok=True)
    (LOG_DIR / "last.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2),
                                        encoding="utf-8")
    if args.json:
        say(json.dumps(summary, ensure_ascii=False, indent=2))
    return 0 if rc == 0 and not summary["errors"] else 1


def build_blueprint() -> bool:
    """在 WSL 副本中生成标准 LeanArchitect 宏并运行 leanblueprint web。"""
    log = LOG_DIR / "web.log"
    say("WSL: lake build :blueprint")
    rc, text = run_logged(["lake", "build", ":blueprint"], VIEW, LOG_DIR / "web-build.log")
    if rc != 0:
        say(f"lake build :blueprint 失败（日志 {LOG_DIR / 'web-build.log'}）")
        return False
    say("WSL: leanblueprint web")
    rc, text = run_logged(["leanblueprint", "web"], VIEW / "blueprint", log)
    if rc != 0:
        say(f"leanblueprint web 失败（日志 {log}）")
        say(text[-2000:])
        return False
    return True


def command_web(args: argparse.Namespace) -> int:
    """`web` 子命令：同步、构建蓝图、生成网页并回传 Windows。"""
    sync(force=args.force)
    if not build_blueprint():
        return 1
    # 与开头的 sync 保持一致：`web --force` 允许覆盖 Windows 上过期的生成物。
    pulled = pull_generated(force=args.force)
    if pulled:
        say("蓝图网页已回传 Windows；用 git status 查看变化。")
    return 0


def show_status() -> None:
    """显示 Windows/WSL 的分支、HEAD、变更和共享缓存状态。"""
    prepare_view()
    for label, repo in (("Windows", ROOT), ("WSL", VIEW)):
        head, branch = repo_head(repo)
        changes = status_paths(repo)
        say(f"{label}: {branch or 'detached'} @ {head[:9]}，变更 {len(changes)} 个"
            + (f"（生成物 {len(generated_changes(repo))}）" if changes else ""))
        if changes:
            for rel in sorted(changes)[:12]:
                say(f"  {rel}")
    lake = VIEW / ".lake"
    if lake.is_symlink():
        say(f"共享缓存: {VIEW}/.lake -> {os.readlink(lake)}")
    else:
        say(f"注意: {VIEW}/.lake 不是共享缓存符号链接")
    whead, _ = repo_head(ROOT)
    shead, _ = repo_head(VIEW)
    if whead == shead:
        say("提交状态: 一致")
    else:
        say(f"提交状态: 不一致（Windows {whead[:9]}，WSL {shead[:9]}）；运行 sync 对齐")


def ref_map(repo: Path, prefix: str) -> dict[str, str]:
    """读取某类 ref 的全名到对象号的映射（用于镜像/清理 Git 元数据）。"""
    out = git_out(repo, "for-each-ref", "--format=%(refname) %(objectname)", prefix)
    result: dict[str, str] = {}
    for line in out.splitlines():
        ref, _, sha = line.partition(" ")
        if ref and sha:
            result[ref] = sha
    return result


def clean_git(force: bool = False) -> None:
    """清理 WSL 副本里仅由历史遗留的 Git 元数据。

    Windows 是 Git 状态的权威。这里仅做“从 Windows 删减 WSL”的清理：
    - 删除 WSL 独有的本地分支；
    - 把同名分支的指针、远端跟踪引用和标签对齐到 Windows；
    - 让过期 reflog 失效并 gc，回收旧 b1/旧 clone 留下的不可达对象。
    必须先 `sync`，确保工作树和提交已经一致；默认拒绝在两边不一致时清理。
    """
    prepare_view()
    whead, _ = repo_head(ROOT)
    shead, _ = repo_head(VIEW)
    if whead != shead or sorted(status_paths(ROOT)) != sorted(status_paths(VIEW)):
        if not force:
            raise SystemExit("先运行 sync，使 Windows/WSL 的 HEAD 和工作树一致后再 clean-git。")
        push_tree(force=True)

    branches = ref_map(VIEW, "refs/heads")
    wbranches = ref_map(ROOT, "refs/heads")
    current = repo_head(VIEW)[1]
    removed, aligned = [], []
    for ref, _ in branches.items():
        name = ref.removeprefix("refs/heads/")
        if ref not in wbranches:
            if name == current:
                raise SystemExit(f"当前 WSL 分支不在 Windows 中: {name}")
            git_check(VIEW, "branch", "-D", name)
            removed.append(name)
    for ref, sha in wbranches.items():
        name = ref.removeprefix("refs/heads/")
        if ref not in branches:
            git_check(VIEW, "branch", name, sha)
            aligned.append(name)
        elif name != current and branches[ref] != sha:
            git_check(VIEW, "branch", "-f", name, sha)
            aligned.append(name)

    for kind in ("refs/remotes/", "refs/tags/"):
        have, want = ref_map(VIEW, kind), ref_map(ROOT, kind)
        for ref in sorted(set(have) - set(want)):
            git(VIEW, "update-ref", "-d", ref)
        for ref, sha in want.items():
            if have.get(ref) != sha:
                git(VIEW, "update-ref", ref, sha)
                aligned.append(ref)

    # 清掉旧 clone/b1 的历史引用后，回收不可达对象与 reflog；.lake 是外部符号链接不受影响。
    git(VIEW, "reflog", "expire", "--expire=now", "--all")
    git(VIEW, "gc", "--prune=now")
    if sorted(status_paths(ROOT)) != sorted(status_paths(VIEW)):
        raise SystemExit("clean-git 后两边 git status 不一致；请运行 sync 重新对齐。")
    say(f"已清理 WSL Git 元数据：删除分支 {removed or '无'}；对齐 {len(aligned)} 项；完成 gc。")


def main(argv: list[str] | None = None) -> int:
    """解析子命令；Windows 上先转交给 WSL 的 python3。"""
    if argv is None:
        argv = sys.argv[1:]
    ensure_wsl_entry(argv)
    parser = argparse.ArgumentParser(description="Windows ↔ WSL Lean 工作台")
    sub = parser.add_subparsers(dest="command", required=True)

    p = sub.add_parser("status", help="显示 Windows/WSL 的 git 与缓存状态")
    p.set_defaults(func=lambda a: (show_status(), 0)[1])

    p = sub.add_parser("setup", help="首次创建 WSL 副本并连接共享缓存")
    p.add_argument("--replace-lake", action="store_true", help="把旧的 WSL 本地 .lake 移出并改成共享缓存链接")
    p.set_defaults(func=lambda a: (setup(a.replace_lake), 0)[1])

    p = sub.add_parser("sync", help="回传 WSL 生成物后，把 Windows 工作树与 git 状态镜像到 WSL")
    p.add_argument("--force", action="store_true", help="丢弃 WSL 上不同步/不同提交的修改")
    p.set_defaults(func=lambda a: (sync(force=a.force), 0)[1])

    p = sub.add_parser("push", help="只把 Windows 镜像到 WSL（要求没有待回传的 WSL 修改）")
    p.add_argument("--force", action="store_true", help="丢弃 WSL 修改")
    p.set_defaults(func=lambda a: (push_tree(force=a.force), 0)[1])

    p = sub.add_parser("pull", help="只把 WSL 中已生成的蓝图网页回传到 Windows")
    p.add_argument("--force", action="store_true", help="覆盖 Windows 的同名生成物")
    p.set_defaults(func=lambda a: (pull_generated(force=a.force), 0)[1])

    p = sub.add_parser("check", help="同步后，在 WSL 中用 lake build / lake env lean 验证")
    p.add_argument("--target", action="append", help="lake build 目标，可重复（默认 Q1）")
    p.add_argument("--only", help="只验证一个 .lean 文件，路径相对仓库根")
    p.add_argument("--timeout", type=float, default=3600)
    p.add_argument("--json", action="store_true")
    p.add_argument("--no-sync", action="store_true", help="不先做 sync")
    p.add_argument("--no-static", action="store_true", help="兼容旧参数的占位；快速检查不做静态验收")
    p.add_argument("--force", action="store_true", help="同步时丢弃 WSL 修改")
    p.set_defaults(func=command_check)

    p = sub.add_parser("web", help="同步后构建 LeanArchitect 宏并运行 leanblueprint web，再回传生成物")
    p.add_argument("--force", action="store_true")
    p.set_defaults(func=command_web)

    p = sub.add_parser("clean-git", help="从 Windows 对齐并清理 WSL 副本的分支、远端引用、reflog 与不可达对象")
    p.add_argument("--force", action="store_true", help="先强制丢弃 WSL 不同步的状态再清理")
    p.set_defaults(func=lambda a: (clean_git(force=a.force), 0)[1])

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
