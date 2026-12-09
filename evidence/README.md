# 验证证据

phase50-historical.json 与 phase58-historical.json 是历史验收回执的选定技术字段，注明原回执 SHA-256，不是 2026-12-09 的新全库验收。

replay-inputs.json 列出本次指定目标重放复用的编译模块哈希及对应源码哈希。编译对象仅用于本机验证，不上传；没有对应编译对象的最新工作模块不会伪装为已验收。

发布时的实际目标重放结果与日志将单独记录。源码清单、导入闭包、依赖锁和公开边界由 scripts/validate_sources.py 检查；这些检查自身不能代替 Lean 内核和数学语义审核。

本次 publication-replay.json 的 6 个检查步骤均成功；5 个源模块重新编译，随后打印并审核主反例的完整类型和传递公理。验证完成后，将整个 Lake 工程原样移入 formalization/，项目内部相对路径和源文件字节保持不变。
