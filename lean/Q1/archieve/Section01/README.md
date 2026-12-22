# Section 01 分层重构试用包

先读 [处理记录](preview/lean/docs/Section01复核.md) 和 [条目定位](preview/lean/docs/Section01接口.md)。preview 包含改后的 Section 01 和八篇文档，未包含 Mathlib 与其他章节，无法单独编译。

补丁仅针对 Zhengshuji/Minimal-Order-Functional-Observers 的 9c5939decc5f489c9f4a6c59372730eaec0b919a。请在该提交的独立工作树内先执行 git apply --check /path/to/Section01.patch，通过后再 git apply /path/to/Section01.patch。新版工作树应按 Result 比对迁移，切勿以 preview 整体覆盖。不要用 --reject 强行套用。此包不替换原 verify.py。

静态复核命令为 python scripts/lean/check_section01_layout.py。实编命令为 python scripts/lean/check_section01_layout.py --build。若本地已存在项目验证器且支持 --target，可直接运行 python scripts/lean/verify.py --target Q1.Section01_ProblemDefinition.Main。构建成功不等同于正文验收。

本次基线重放补丁通过，原有 223 个声明的主体在忽略注释和首尾空白后无变化。移除 DEC_succ 的类型配对后，检查器返回失败。当前环境缺少 Lean 和项目验证器，未通过实编验收。
