# Q005 frontier 2 search log

## 0. 运行信息

- 日期：2026-08-26（Asia/Shanghai）。
- 范围：10–20 项 bounded focused survey；实际候选 16 项，保存 12 份 PDF、12 份 raw extracted text 与 12 份 clean search copy。
- primary-first：arXiv、期刊官网、DOI、作者主页、Numdam/Centre Mersenne、Stacks Project、Springer book page。
- 所有网络检索只用于本隔离包；未写根目录或冻结包。
- 曾尝试并行 subagent，但当前 team concurrency slots 已满，故由本 agent 单线程完成；这不改变 source validation 标准。

## 1. 初始问题分解

1. `Alper good moduli arbitrary algebraic spaces Theorem 6.6`
2. `Alper adequate moduli locally separated Zariski locally affine diagonal`
3. `Rydh geometric quotient categorical non locally separated strongly geometric`
4. `Keel Mori coarse moduli finite inertia`
5. `gerbe morphism to algebraic space fppf sheafification isomorphism classes`
6. `rigidification normal subgroup inertia fppf gerbe AOV Appendix A`
7. `imperfect field finite linearly reductive group purely inseparable splitting`
8. `nonabelian H1 forms automorphism group scheme fppf gerbe band H2 Giraud`
9. `Theta surjective saturated open gluing adequate good moduli`

## 2. 官方结果定位

### Alper good

- arXiv: https://arxiv.org/abs/0804.2242
- journal/DOI: https://doi.org/10.5802/aif.2833
- 命中：Theorem 6.6 的 target 是 arbitrary algebraic spaces；locally noetherian 假设在 source stack。
- 本包用法：相对 \(\Theta\times X\to X\)，不是直接把 adequate theorem 扩张。

### Alper adequate

- arXiv: https://arxiv.org/abs/1005.2398
- official PDF: https://content.algebraicgeometry.nl/2014-4/2014-4-022.pdf
- DOI: https://doi.org/10.14231/AG-2014-022
- 命中：Theorem 7.2.1、Proposition 9.3.4、Theorems 9.7.5–9.7.6。
- 边界：§7 的 arbitrary-target universality 是 belief，不是 theorem；Remark 7.1.3 反例只针对条件 (a)–(c)。

### Rydh 与 Keel–Mori

- Rydh arXiv: https://arxiv.org/abs/0708.3333
- author PDF: https://davidrydh.se/papers/quotients20120504.pdf
- DOI: https://doi.org/10.1090/S1056-3911-2013-00615-3
- Keel–Mori journal: https://annals.math.princeton.edu/articles/13073
- Keel–Mori arXiv: https://arxiv.org/abs/alg-geom/9508012
- 命中：geometric vs strongly geometric categorical边界；finite stabilizer existence。

### AHLH / AHR / Alper local

- AHLH arXiv: https://arxiv.org/abs/1812.01128
- AHLH DOI: https://doi.org/10.1007/s00222-023-01214-4
- AHR Luna official: https://annals.math.princeton.edu/2020/191-3/p01
- AHR Luna DOI: https://doi.org/10.4007/annals.2020.191.3.1
- AHR étale local: https://arxiv.org/abs/1912.06162
- Alper local official: https://www.jstage.jst.go.jp/article/tmj/64/1/64_105/_article/-char/en
- 命中：AHLH Lemma 3.32、Theorem 4.1、Lemma 4.4；LR stabilizer局部 quotient边界。

### AOV / ACV / gerbe

- AOV arXiv: https://arxiv.org/abs/math/0703310
- AOV official: https://www.numdam.org/articles/10.5802/aif.2378/
- corrigendum: https://www.numdam.org/articles/10.5802/aif.2869/
- ACV arXiv: https://arxiv.org/abs/math/0106211
- ACV DOI: https://doi.org/10.1081/AGB-120022434
- Stacks gerbes: https://stacks.math.columbia.edu/tag/06QB
- Tags used: 06QD、06QH、0DUF、0497、04UV。
- Giraud official book: https://link.springer.com/book/10.1007/978-3-662-62103-5
- 命中：normal inertia rigidification、fppf gerbe、LR fpqc descent、imperfect pure-inseparable splitting、banded nonabelian cohomology。

### Romagny

- arXiv: https://arxiv.org/abs/math/0305243
- author PDF: https://imag.umontpellier.fr/~romagny/articles/group_actions.pdf
- DOI: https://doi.org/10.1307/mmj/1114021093
- 用途：group action/quotient stack术语交叉核验，非核心 theorem source。

## 3. Matlas 与语义搜索记录

依 arXiv skill 对模糊检索尝试 `Matlas mathematics literature semantic search algebraic stacks gerbe coarse moduli adequate` 及域名定向查询。公开搜索只返回 Matlas 系统论文（arXiv:2604.17484）而未暴露可复跑的 corpus query endpoint；因此没有伪造 Matlas 命中。后续改用精确定理号、官方全文 `rg` 与 arXiv/期刊 metadata 交叉检索。

## 4. 下载与文本处理

- PDF 保存于 `CodexAIGC.papers`，文件名均以 `CodexAIGC.` 开头。
- `pdftotext -layout -enc UTF-8` 输出保存于 `CodexAIGC.sources`。
- 原始抽取文本保留不改；其中 PDF 图表可能产生 form-feed 或其他 C0。
- `CodexAIGC.clean` 仅机械删除除 TAB/LF/CR 外 C0 与 DEL，作为搜索副本；数学核验回到 PDF/定理号。
- Giraud 专著受出版访问限制，未保存整书 PDF；只保存 verified metadata 与章节定位，未声称逐页阅读全文。

## 5. 失败路径与纠正

1. **失败路径：**从 \(k[X]^H=k\) 外推 arbitrary algebraic-space categorical quotient。  
   **纠正：**使用相对 Θ good-moduli universality与 fppf atlas descent。
2. **失败路径：**adequate Theorem 7.2.1 被误读为 arbitrary targets。  
   **纠正：**保留 locally separated/Zariski-locally affine diagonal量词；本例另证。
3. **失败路径：**Keel–Mori 假设不满足就声称 theorem 排除 coarse。  
   **纠正：**不适用只是一条边界；真正反证来自 categorical constant + 两个几何类。
4. **失败路径：**neutral relative gerbe 写成 product。  
   **纠正：**\(K\) 对 \(W\) 权 \(-1\)，保留 \(N\rtimes H\) twisting。
5. **失败路径：**把 purely inseparable splitting当成 ordinary Galois descent。  
   **纠正：**使用 fppf cocycle on \(L\otimes_kL\)，并记录还可能需要 \(\sqrt\kappa\)。
6. **失败路径：**对已有 \(k\)-rational \(T\) 引入虚假的 \(H^2\) obstruction。  
   **纠正：**其 residual gerbe \(BS_T\) neutral；\(H^2\) 仅留给无 rational basepoint 的 nonneutral gerbe。

## 6. 截止规则

调研在以下条件满足后停止扩张候选集：A 的 arbitrary-target 命题有完整 proof chain；B 的 adequate/good obstruction 与 gluing theorem均有 primary locator；C 的 \(H^1/H^2\) 分工与 imperfect fppf necessity 有 primary source。未继续收集与这三项无直接 claim coverage 的一般 GIT/stack survey。
