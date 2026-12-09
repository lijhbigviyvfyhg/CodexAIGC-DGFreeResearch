# Q005 frontier 2：范围与复跑

本隔离包只研究 rank-zero ((1,1,2)) DG free algebra 参数栈的 coarse、good、adequate 与 gerbe 边界。它不修改根数据库，也不修改已经冻结的 Q005、small-characteristic 或 imperfect-characteristic-three 包。

核心新结论是相对 Θ 收缩定理：对有效线性栈、translation-rigidified 线性栈及完整 DG 栈，到任意 algebraic space 的每个映射都唯一经 \(\operatorname{Spec}k\) 分解。因此三者都有全范畴 categorical quotient 点，但都没有 coarse moduli space；这里不再假设 target locally separated。

主要文件：

- `CodexAIGC.frontier2_theorems.zh-CN.md`：A/B/C 三问的定理、证明、边界。
- `CodexAIGC.frontier2_literature_notes.zh-CN.md`：候选文献与精读摘要。
- `CodexAIGC.claim_source_matrix.md`：claim ID、假设、primary locator 与推理角色。
- `CodexAIGC.papers.json`：以 title 为唯一主键的文献数据库。
- `CodexAIGC.search_log.md`：联网检索、下载与失败路径。
- `CodexAIGC.verify_frontier2.py`：只读校验器。
- `CodexAIGC.frontier2_certificate.json`：结论边界和复跑命令。
- `CodexAIGC.manifest.json`：除自身外全部文件的 SHA-256 与字节数。

复跑：

```powershell
python .\CodexAIGC.verify_frontier2.py --check-only
python .\CodexAIGC.verify_frontier2.py --check-only --strict
```

`CodexAIGC.sources` 保存原始 PDF 提取文本，可能含 PDF 提取器产生的 form-feed；`CodexAIGC.clean` 是删除坏 C0 控制字符后的检索副本。数学引用以 PDF 页码、定理号和官方元数据为准，不以提取文本行号为出版定位。
