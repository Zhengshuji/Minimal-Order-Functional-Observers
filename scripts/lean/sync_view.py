#!/usr/bin/env python3
"""将当前项目同步到 WSL 里的查看副本。

目标目录：~/WorkSpace/lean4/Minimal-Order-Functional-Observers。
只在 WSL 中运行（或显式 --force）时执行；CI 中自动跳过。
Lean 验收脚本只在验收通过后调用本模块。
"""
from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_DEST = Path("WorkSpace") / "lean4" / "Minimal-Order-Functional-Observers"
# 构建缓存、本地验收产物与旧归档不进入查看副本。
RSYNC_EXCLUDES = (
    "/.git",
    "/.lake",
    "/.verify",
    "/.venv",
    "/Q1/archieve",
    "/docs/成果/archieve",
    "/docs/成果/tmp",
    "/blueprint/web",
    "/blueprint/print",
    "/home_page/_site",
    "/waiting",
    "/tmp",
    "__pycache__",
    "*.pyc",
    "*.paux",
)


def in_wsl() -> bool:
    if os.environ.get("WSL_DISTRO_NAME"):
        return True
    try:
        return "microsoft" in Path("/proc/version").read_text(
            encoding="utf-8", errors="ignore").lower()
    except OSError:
        return False


def sync(dest: Path | None = None, *, force: bool = False) -> Path | None:
    """镜像当前项目；非 WSL 或 CI 环境直接跳过并返回 None。"""
    if os.environ.get("CI") and not force:
        return None
    if not force and not in_wsl():
        return None
    rsync = shutil.which("rsync")
    if rsync is None:
        raise SystemExit("view sync: rsync not found")
    target = (dest.expanduser() if dest else Path.home() / DEFAULT_DEST)
    target.mkdir(parents=True, exist_ok=True)
    cmd = [rsync, "-a", "--delete"]
    cmd += [f"--exclude={item}" for item in RSYNC_EXCLUDES]
    cmd += [f"{ROOT}/", f"{target}/"]
    subprocess.run(cmd, check=True)
    print(f"view sync: {ROOT} -> {target}", flush=True)
    # leanblueprint web 读取 .lake/build/blueprint；只同步这一部分导出数据。
    export = ROOT / ".lake" / "build" / "blueprint"
    if export.is_dir():
        target_export = target / ".lake" / "build" / "blueprint"
        target_export.mkdir(parents=True, exist_ok=True)
        subprocess.run([rsync, "-a", "--delete", f"{export}/", f"{target_export}/"], check=True)
        print(f"view sync: {export} -> {target_export}", flush=True)
    return target


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dest", type=Path, default=None, help="覆盖默认目标目录")
    parser.add_argument("--force", action="store_true", help="不在 WSL 时也执行同步")
    args = parser.parse_args(argv)
    sync(args.dest, force=args.force)
    return 0


if __name__ == "__main__":
    sys.exit(main())
