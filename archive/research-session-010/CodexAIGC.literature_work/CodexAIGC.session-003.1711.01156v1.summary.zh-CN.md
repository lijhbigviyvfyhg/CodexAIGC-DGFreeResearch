# Session 003：arXiv:1711.01156v1 全文审计摘要

## 完成状态

- 目标论文：*DG polynomial algebras and their homological properties*，arXiv:1711.01156v1。
- 文本阅读：20/20 个 PDF 物理页，覆盖率 100%。
- 视觉核验：公式密集的物理页 2–19 共 18/18 页均由 130 dpi 渲染图核对；第 1 页为摘要/引言，第 20 页为参考文献，直接以 PDF 与 layout 核对。
- 原有定向阅读、数据库条目、搜索日志均已检查；原“仅定向阅读”状态已升级为 `already_read`。
- 未修改根 README、ledger、SQLite、主 session 或 `CodexAIGC.literature_work` 之外的任何文件。

## 最重要结论

论文的微分分类与同构分类是可保留的，但同调性质部分有一处会向下游传播的核心代数错误。

令非平凡正规形 `A=A(1,0,...,0)`，则 `d(x_i)=x_1x_i`。对总次数为 `q` 的齐次多项式，独立复算得到

```text
d(f)=x_1f  (q 奇),
d(f)=0     (q 偶).
```

所以

```text
H^(2q+1)(A)=0,
H^(2q)(A)≅k[x_2,...,x_n]_(2q),
H(A)≅k[x_2,...,x_n]^(2).
```

这是真正的二次 Veronese 子环，不是 Proposition 5.1 所称的自由多项式环。最小反例 `n=3`：

```text
[x_2^2][x_3^2]=[x_2x_3]^2,
H(A)≅k[a,b,c]/(ac-b^2).
```

因此：

1. Theorems 3.1、4.1 与 Corollaries 4.2/4.3 复算通过。
2. Proposition 5.1 在 `n>=3` 的“polynomial/free”断言错误；其偶/奇次向量空间计算主体可修正保留。
3. Theorem 5.2 的形式性普遍保留，因为修正后的 Veronese 子环仍以 cocycles 嵌入并拟同构到 `A`。
4. 非平凡 `n>=3` 时该 Veronese 锥顶奇异，所以 `A` 不 homologically smooth；原文“全部 smooth”错误。
5. 令 `m=n-1`。对 `m>=2`，二次 Veronese 的 canonical module 为 `⊕_q S_(2q-m)`，故仅 `m` 偶时 Gorenstein；再加 `m=0,1` 低维例外。于是原“全部 Gorenstein”至少在所有偶数 `n>=4` 失败。
6. Corollary 6.3 在 `n>=3` 错误：实际 `H(A)` 不满足 Theorem 6.2 的自由 polynomial 假设，而且非 smooth 已直接排除任何 CY 维数。
7. Theorems 6.2、6.4 是与 Proposition 5.1 相独立的强条件命题。逐式视觉/符号核验与 `m=1`、`m=2` 小例未发现反例；本 session 未把其一般 chain map 形式化到 Lean。
8. Corollary 6.5 的 rank-one 零微分结论独立成立，并与 arXiv:1805.02001v1 Proposition 6.2/Remark 6.3 对同一个 `k<x>=k[x]` 对象直接矛盾；独立 `RHom` 计算支持本篇的 rank-one 0-CY 一侧。

## 与 arXiv:1805.02001v1 的证据级关系

1805.02001 在 PDF 第 1–2 页以 `[MGYC]` 明确引用本篇，并在第 2 页转述其 polynomial DG algebra 的 CY 结论；第 29 页参考文献给出同一题名与 DOI。其第 24 页 Proposition 6.2/Remark 6.3 虽未在局部再次标 `[MGYC]`，却对所有零微分 DG free algebras 作非 Gorenstein/非 CY 断言。rank one 时 free 与 polynomial 底层代数完全相等，因此这是精确对象上的逻辑冲突，而非仅主题相似。

同时，本篇 `n>=3` 的非平凡 CY 结论自身受 Veronese 错误影响；所以 `[MGYC]` 只能用于 rank-one 边界校准，不能作为高秩 free algebra 同调性质的可靠支持。

## 参考文献扫描

新增 1 篇（上限 5 篇）：Victor Ginzburg，*Calabi-Yau algebras*，arXiv:`math/0612139v3`。这是本篇 `[Gin]` 的官方原始记录；原文把作者写成 “Ginzberg”、题名单数、arXiv 号写成 `math.AG/0612.139`。PDF 已下载，官方元数据已核验，但明确记为 `already_downloaded`，不冒充 79 页全文已读。其余参考文献未为凑数而新增。

## 产物

- `CodexAIGC.1711.01156v1.page_by_page.zh-CN.md`：每个物理页一段的中文摘要，逐页区分 `[原文]`、`[复算]`、`[疑点]`。
- `CodexAIGC.1711.01156v1.theorem_dependency.zh-CN.md`：定理依赖图、有效范围表与错误传播链。
- `CodexAIGC.1711.01156v1.relation_to_1805.02001.zh-CN.md`：明示引用位置、rank-one 精确冲突与高秩证据边界。
- `CodexAIGC.1711.01156v1.targeted_reading.zh-CN.md`：保留历史记录并注明已被全文审计升级。
- `CodexAIGC.papers.json`、`CodexAIGC.search_log.md`：状态、计数、来源与参考文献扫描已更新。
- `CodexAIGC.1711.01156v1.audit_manifest.json`：文件清单、覆盖率、哈希与审计判定（在本摘要之后生成）。

## 文件哈希（生成 manifest 前的稳定产物）

| 文件 | 字节 | SHA-256 |
|---|---:|---|
| `CodexAIGC.papers/CodexAIGC.1711.01156v1.pdf` | 253,208 | `252CFEE6CDF2DBC35E48F89D649837F50D3C6C138EE95B25D3549A87C317F32F` |
| `CodexAIGC.1711.01156v1.layout.txt` | 88,692 | `15EA5FE912D031EB374BF4694D8CDEFFBECBD8EE1625E1A8C79B62DBABB64295` |
| `CodexAIGC.1711.01156v1.targeted_reading.zh-CN.md` | 2,740 | `E174FA092CC8060721BDA5D21FDA6A8A265028FA297A9A65FED53802AE6F91F9` |
| `CodexAIGC.1711.01156v1.page_by_page.zh-CN.md` | 13,761 | `2E1EE521441F4AB3342EECDEAA3477DD711F79884D51CB1C533D744190719A5B` |
| `CodexAIGC.1711.01156v1.theorem_dependency.zh-CN.md` | 5,624 | `856B31438BA96B5188C847DCA79D9F33AFCAD3D0A8EE1875CAFDF7F2FA0C3A03` |
| `CodexAIGC.1711.01156v1.relation_to_1805.02001.zh-CN.md` | 4,367 | `A1A1C4E9BD5A63B79FB4F04F06AAA3E453C3C0E7304CD2C228F2AF0BF58220FE` |
| `CodexAIGC.papers.json` | 22,061 | `430B8774079BA044465CCA1118EDAF98AF81BF4D06FA78194B5185C1E461CAA5` |
| `CodexAIGC.search_log.md` | 10,740 | `42EEFECBDF8A1EA528C43F800C585B8D689CFBCA4C5C2EDC54A013AB67A713A8` |
| `CodexAIGC.papers/CodexAIGC.math.0612139v3.pdf` | 1,024,879 | `EF22F5B752597AB08A4073B65B56DA459C601842EA98AD1A217369C9CD5C5BFF` |

## 未决边界与建议

1. Theorem 6.2 与 Theorem 6.4 的一般补指标 chain map 可单独做 Lean/符号化验证；优先级低于已经有显式小反例的 Proposition 5.1。
2. 可把正确的 Veronese 上同调代入 canonical module 与 bimodule duality，给非平凡例建立按 `n` 奇偶分层的完整 Gorenstein/非 CY 定理。
3. 若研究 journal 版是否修正 v1，应另建版本对照任务；本次严格只审 arXiv v1。

## 生成式 AI 说明

逐页摘要、复算说明、依赖图与本 session 摘要由 Codex 辅助生成；原论文陈述、独立代数复算和待证边界已显式分栏。所有引用位置均回到本地 PDF/官方 arXiv 记录核对，未把搜索摘要当作数学证明。
