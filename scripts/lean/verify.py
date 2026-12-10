#!/usr/bin/env python3
"""把 Windows 侧的 lean/ 同步到 WSL 镜像，然后跑 lake build 和静态检查。

这个脚本只做三件事，不产生任何 git 提交、不碰远端：

1. rsync 同步（Windows 工作区 -> WSL 本地镜像，含未提交改动）；
2. 在镜像里 `lake build`（默认 Q1.All），抓 error/warning；
3. 在 Windows 侧跑 scripts/lean 下的四个静态检查。

用法::

    python scripts/lean/verify.py
    python scripts/lean/verify.py --target Q1.Section04_MinimalOrder.Main
    python scripts/lean/verify.py --only lean/Q1/Section03_ParametricComplexity/Subsection01_SizeBounds/R03_01_01_CoefficientSize/Beta.lean
    python scripts/lean/verify.py --no-static --timeout 3600

退出码：0 全部通过 / 1 参数或内部错误 / 2 环境预检失败 / 3 同步失败
/ 4 Lean 构建失败 / 5 静态检查失败。
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import threading
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = REPO_ROOT / "lean"
RESULT_DIR = REPO_ROOT / ".verify"

DEFAULT_MIRROR = "q1-build"          # $HOME 下
DEFAULT_LAKE_CACHE = "q1-lake"       # lean/.lake 指向的共享缓存
DEFAULT_TARGET = "Q1.All"

STATIC_CHECKS = [
    "scripts/lean/check_dependency_closure.py",
    "scripts/lean/check_mapping.py",
    "scripts/lean/check_no_placeholders.py",
    "scripts/lean/check_import_graph.py",
]

TARGET_RE = re.compile(r"^[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)*$")
ERR_RE = re.compile(r"^(?P<file>[^:\s][^:]*):(?P<line>\d+):(?P<col>\d+):\s*(?P<sev>error|warning):\s*(?P<msg>.*)$")
BARE_ERR_RE = re.compile(r"^error:\s*(?P<msg>.*)$")
BARE_WARN_RE = re.compile(r"^warning:\s*(?P<msg>.*)$")
LOC_IN_MSG_RE = re.compile(r"^(?P<file>[^:\s][^:]*\.lean):(?P<line>\d+):(?P<col>\d+):\s*(?P<msg>.*)$")
FILE_PREFIX_RE = re.compile(r"^(?P<file>[^:\s][^:]*\.lean):\s+(?P<msg>.*)$")


class Fail(Exception):
    """带退出码的失败。"""

    def __init__(self, code: int, message: str) -> None:
        super().__init__(message)
        self.code = code


def say(text: str = "") -> None:
    print(text, flush=True)


def win_to_wsl(path: Path) -> str:
    """C:\\a\\b -> /mnt/c/a/b；不支持非盘符路径。"""
    s = str(path.resolve())
    drive, rest = os.path.splitdrive(s)
    if not drive or len(drive) < 2:
        raise Fail(2, f"无法把 Windows 路径转换成 WSL 路径: {s}")
    rest = rest.replace("\\", "/").lstrip("/")
    return f"/mnt/{drive[0].lower()}/{rest}"


def wsl_cmd(args: list[str], distro: str | None) -> list[str]:
    base = ["wsl.exe"]
    if distro:
        base += ["-d", distro]
    return base + ["-e"] + args


def run(cmd: list[str], timeout: float, cwd: Path | None = None) -> tuple[int, str]:
    env = dict(os.environ)
    env["WSL_UTF8"] = "1"
    try:
        proc = subprocess.run(
            cmd, cwd=str(cwd) if cwd else None, env=env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout,
        )
        return proc.returncode, proc.stdout.decode("utf-8", errors="replace")
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout or b""
        return 124, out.decode("utf-8", errors="replace") + f"\n[超时] {timeout:.0f}s 内未结束\n"
    except FileNotFoundError:
        raise Fail(2, f"命令不存在: {cmd[0]}")


def run_streaming(cmd: list[str], timeout: float, log_path: Path) -> tuple[int, str]:
    """边跑边把输出写进日志，长构建也能看到进度；超时保留已产出的日志。"""
    env = dict(os.environ)
    env["WSL_UTF8"] = "1"
    chunks: list[bytes] = []
    proc = subprocess.Popen(
        cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )

    def reader() -> None:
        assert proc.stdout is not None
        for line in proc.stdout:
            chunks.append(line)

    thread = threading.Thread(target=reader, daemon=True)
    thread.start()

    started = time.time()
    last_report = started
    timed_out = False
    while proc.poll() is None:
        time.sleep(1)
        now = time.time()
        if now - started > timeout:
            proc.kill()
            timed_out = True
            break
        if now - last_report >= 30:
            say(f"  构建中… {int(now - started)}s，输出 {len(chunks)} 行")
            last_report = now
    thread.join(10)
    if proc.poll() is None:
        proc.kill()

    text = b"".join(chunks).decode("utf-8", errors="replace")
    if timed_out:
        text += f"\n[超时] {timeout:.0f}s 内未结束，已中止\n"
    log_path.write_text(text, encoding="utf-8", errors="replace")
    return (124 if timed_out else proc.returncode or 0), text


def wsl_bash(script: str, distro: str | None, timeout: float) -> tuple[int, str]:
    return run(wsl_cmd(["bash", "-lc", script], distro), timeout)


def preflight(distro: str | None, mirror: str, cache: str) -> str:
    """检查 WSL 可用、elan/lake 就位，返回 WSL 的 $HOME。"""
    rc, out = wsl_bash("echo ok", distro, 60)
    if rc != 0 or "ok" not in out:
        raise Fail(2, f"WSL 不可用（wsl.exe 返回 {rc}）:\n{out.strip()[:400]}")

    rc, out = wsl_bash("echo $HOME", distro, 60)
    home = out.strip().splitlines()[-1] if out.strip() else ""
    if rc != 0 or not home.startswith("/"):
        raise Fail(2, f"读取 WSL $HOME 失败: {out.strip()[:400]}")

    rc, out = wsl_bash('export PATH=$HOME/.elan/bin:$PATH; command -v lake || true', distro, 60)
    if rc != 0 or "lake" not in out:
        raise Fail(2, "WSL 里找不到 lake；请确认 $HOME/.elan/bin 已安装（export PATH=$HOME/.elan/bin:$PATH）")

    rc, out = wsl_bash(f"ls -d {home}/{cache} 2>/dev/null || true", distro, 60)
    if rc != 0 or not out.strip():
        say(f"提示: 共享缓存 {home}/{cache} 不存在，首次构建会重新编译（很慢）")

    rc, out = wsl_bash(f"df -Pk {home} | tail -n 1", distro, 60)
    if rc == 0 and out.strip():
        say(f"磁盘: {' '.join(out.split()[:4])}")
    return home


def git_summary() -> dict:
    """只报告，不阻断；提醒镜像里会包含未提交内容。"""
    info: dict = {}
    rc, out = run(["git", "status", "--porcelain=v1", "--branch"], 60, cwd=REPO_ROOT)
    if rc != 0:
        return {"error": out.strip()[:200]}
    lines = out.splitlines()
    head = lines[0] if lines else ""
    m = re.search(r"\[(.*)\]", head)
    info["branch"] = head.split("...")[0].replace("## ", "").strip() if head else ""
    info["tracking"] = m.group(1) if m else ""
    info["dirty"] = len([ln for ln in lines[1:] if ln.strip()])
    return info


def sync(distro: str | None, home: str, mirror: str, timeout: float) -> str:
    """rsync 单向镜像，保留 .lake 符号链接；返回镜像里的 lean 目录。"""
    mirror_lean = f"{home}/{mirror}/lean"
    rc, out = wsl_bash(
        f"mkdir -p {mirror_lean} && cd {mirror_lean} && "
        f"if [ ! -e .lake ] && [ ! -L .lake ]; then ln -s $HOME/{DEFAULT_LAKE_CACHE} .lake; fi; "
        f"readlink .lake || true",
        distro, 120,
    )
    if rc != 0:
        raise Fail(3, f"创建镜像目录失败:\n{out.strip()[:600]}")
    say(f"镜像: {mirror_lean}  (.lake -> {out.strip() or '无'})")

    src = win_to_wsl(LEAN_DIR) + "/"
    rc, out = run(
        wsl_cmd(
            ["rsync", "-a", "--delete", "--exclude=/.lake", "--exclude=/.git", src, mirror_lean + "/"],
            distro,
        ),
        timeout,
    )
    if rc != 0:
        raise Fail(3, f"rsync 同步失败（{rc}）:\n{out.strip()[:1500]}")
    return mirror_lean


def build_targets(distro: str | None, mirror_lean: str, targets: list[str], only: str | None, timeout: float, log_path: Path) -> tuple[int, str]:
    base = f"export PATH=$HOME/.elan/bin:$PATH; cd {mirror_lean} || exit 3; "
    if only:
        rel = Path(only)
        try:
            rel = rel.resolve().relative_to(LEAN_DIR.resolve())
        except ValueError:
            raise Fail(1, f"--only 必须是 lean/ 下的路径: {only}")
        wsl_file = f"{mirror_lean}/{rel.as_posix()}"
        script = base + f"flock -w 600 /tmp/q1-lean-build.lock lake env lean '{wsl_file}' 2>&1"
    else:
        script = base + f"flock -w 600 /tmp/q1-lean-build.lock lake build {' '.join(targets)} 2>&1"
    return run_streaming(wsl_cmd(["bash", "-lc", script], distro), timeout, log_path)


def parse_output(text: str) -> dict:
    errors, warnings, sorry = [], [], []
    kinds: dict[str, int] = {}
    for line in text.splitlines():
        line = line.rstrip()
        m = ERR_RE.match(line)
        if m:
            item = {
                "file": m.group("file"),
                "line": int(m.group("line")),
                "col": int(m.group("col")),
                "msg": m.group("msg").strip(),
            }
            if m.group("sev") == "error":
                errors.append(item)
            else:
                warnings.append(item)
                kinds["局部警告"] = kinds.get("局部警告", 0) + 1
            continue
        m = BARE_ERR_RE.match(line)
        if m:
            errors.append({"file": "", "line": 0, "col": 0, "msg": m.group("msg").strip()})
            continue
        m = BARE_WARN_RE.match(line)
        if m:
            msg = m.group("msg").strip()
            loc = LOC_IN_MSG_RE.match(msg)
            if loc:
                msg = loc.group("msg").strip()
                item = {"file": loc.group("file"), "line": int(loc.group("line")),
                        "col": int(loc.group("col")), "msg": msg}
            else:
                pre = FILE_PREFIX_RE.match(msg)
                if pre:
                    msg = pre.group("msg").strip()
                    item = {"file": pre.group("file"), "line": 0, "col": 0, "msg": msg}
                else:
                    item = {"file": "", "line": 0, "col": 0, "msg": msg}
            warnings.append(item)
            kind = "module system 提示" if "module system" in msg else "其它警告"
            kinds[kind] = kinds.get(kind, 0) + 1
        if "uses 'sorry'" in line:
            sorry.append(line.strip())
    return {"errors": errors, "warnings": warnings, "warning_kinds": kinds, "sorry": sorry}


def run_static() -> list[dict]:
    results = []
    for rel in STATIC_CHECKS:
        path = REPO_ROOT / rel
        if not path.exists():
            results.append({"check": rel, "rc": 127, "tail": "脚本不存在"})
            continue
        rc, out = run([sys.executable, str(path)], 600, cwd=REPO_ROOT)
        tail = "\n".join(out.strip().splitlines()[-6:])
        results.append({"check": rel, "rc": rc, "tail": tail})
        say(f"  {rel}: {'通过' if rc == 0 else f'失败（rc={rc}）'}")
    return results


def main() -> int:
    ap = argparse.ArgumentParser(description="同步到 WSL 并验证 Lean 构建")
    ap.add_argument("--target", action="append", metavar="LIB", help=f"lake 目标，可重复（默认 {DEFAULT_TARGET}）")
    ap.add_argument("--only", metavar="FILE", help="只检查单个 .lean 文件（lake env lean），路径相对仓库根")
    ap.add_argument("--distro", metavar="NAME", help="WSL 发行版名（默认用默认发行版）")
    ap.add_argument("--mirror", default=DEFAULT_MIRROR, help="WSL $HOME 下的镜像目录名")
    ap.add_argument("--timeout", type=float, default=3600, help="构建超时秒数（默认 3600）")
    ap.add_argument("--no-static", action="store_true", help="跳过静态检查")
    ap.add_argument("--json", action="store_true", help="只输出 JSON 摘要")
    args = ap.parse_args()

    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")

    targets = args.target or [DEFAULT_TARGET]
    for t in targets:
        if not TARGET_RE.match(t):
            say(f"非法的 lake 目标: {t}")
            return 1

    RESULT_DIR.mkdir(parents=True, exist_ok=True)
    log_path = RESULT_DIR / "build.log"
    json_path = RESULT_DIR / "last.json"

    started = time.time()
    summary: dict = {"ok": False, "targets": targets, "only": args.only}
    build_rc = None
    try:
        git = git_summary()
        summary["git"] = git
        if not args.json:
            say(f"分支: {git.get('branch', '?')} {git.get('tracking', '')}  未提交文件: {git.get('dirty', '?')}")

        say("阶段 1/4 预检")
        home = preflight(args.distro, args.mirror, DEFAULT_LAKE_CACHE)

        say("阶段 2/4 同步到 WSL 镜像")
        mirror_lean = sync(args.distro, home, args.mirror, 900)

        say(f"阶段 3/4 构建 {' '.join(targets) if not args.only else args.only}")
        t0 = time.time()
        build_rc, out = build_targets(args.distro, mirror_lean, targets, args.only, args.timeout, log_path)
        build_secs = round(time.time() - t0, 1)
        parsed = parse_output(out)
        kinds = "、".join(f"{k} {v}" for k, v in parsed["warning_kinds"].items())
        say(f"  用时 {build_secs}s，rc={build_rc}，error={len(parsed['errors'])}，warning={len(parsed['warnings'])}"
            + (f"（{kinds}）" if kinds else "")
            + f"，sorry 声明={len(parsed['sorry'])}")
        summary["build"] = {"rc": build_rc, "seconds": build_secs, **parsed, "log": str(log_path)}

        static = []
        if not args.no_static:
            say("阶段 4/4 静态检查")
            static = run_static()
        summary["static"] = static

        ok = build_rc == 0 and not parsed["errors"] and all(s["rc"] == 0 for s in static)
        summary["ok"] = ok
        summary["seconds"] = round(time.time() - started, 1)
        json_path.write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")

        if args.json:
            say(json.dumps(summary, ensure_ascii=False, indent=2))
            return 0 if ok else (4 if build_rc else 5)

        if ok:
            say(f"结果: 通过（{summary['seconds']}s）")
        else:
            say("结果: 失败")
        for e in parsed["errors"][:15]:
            loc = f"{e['file']}:{e['line']}:{e['col']}" if e["file"] else "(lake)"
            say(f"  错误 {loc}  {e['msg']}")
        if len(parsed["errors"]) > 15:
            say(f"  …… 另有 {len(parsed['errors']) - 15} 条，见 {log_path}")
        if parsed["sorry"]:
            say(f"  注意: 有 {len(parsed['sorry'])} 处 sorry（编译通过但证明未完成）")
        say(f"日志: {log_path}")
        say(f"摘要: {json_path}")
        if not ok:
            if build_rc:
                return 4
            return 5
        return 0
    except Fail as exc:
        say(f"失败（阶段退出码 {exc.code}）: {exc}")
        summary["ok"] = False
        summary["error"] = str(exc)
        summary["phase"] = exc.code
        json_path.write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")
        return exc.code
    except KeyboardInterrupt:
        say("已中断")
        return 1


if __name__ == "__main__":
    sys.exit(main())
