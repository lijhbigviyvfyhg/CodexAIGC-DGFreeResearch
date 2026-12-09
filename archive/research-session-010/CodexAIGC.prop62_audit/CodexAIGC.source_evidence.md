# Proposition 6.2 原文定位证据

## 版本与本地载体

- 目标版本：Mao--Xie--Yang--Abla, arXiv:1805.02001v1（2018-05-05）。
- 本地 PDF：`../CodexAIGC.literature_work/CodexAIGC.papers/CodexAIGC.1805.02001v1.pdf`。
- 本地 TeX：`../CodexAIGC.literature_work/CodexAIGC.sources/CodexAIGC.1805.02001v1.tex`。
- 已渲染视觉证据：`../CodexAIGC.literature_work/CodexAIGC.tmp/pdfs/CodexAIGC.1805.02001v1.page-24.png`。

## 精确位置表

| 位置 | 内容 | 审计用途 |
|---|---|---|
| PDF 第 24 页；TeX 2562--2570 | Definition 6.1 | 论文采用的 Gorenstein 判据是 `dim_k H(RHom_A(k,A))=1`，不是某个更强的 AS-Gorenstein 条件。 |
| PDF 第 24 页；TeX 2574--2576 | Proposition 6.2 | 假设 `H(A)` 由 `n` 个一次闭元的上同调类自由生成；结论包含“非 Gorenstein、Koszul、homologically smooth”。原文没有写 `n>=2`。 |
| PDF 第 24 页；TeX 2578--2586 | 半自由分解 | 作者构造含 `1, Sigma e_{y_1},...,Sigma e_{y_n}` 的有限零次半基；这一部分支持 Koszul 与 compact/smooth 结论。 |
| PDF 第 24 页；TeX 2587--2592 | `Hom_A(F,A)` | 作者算得 `H^0` 至少/恰为 `n` 维，然后不分 `n` 直接推出非 Gorenstein；这正是低维断裂点。 |
| PDF 第 24 页；TeX 2594--2595 | Remark 6.3 | 把错误扩大成“任意平凡 DG free algebra 都非 Gorenstein”，并据 Proposition 6.4 声称由此排除 Calabi--Yau。 |
| PDF 第 2 页；TeX 173--179 | Introduction / Theorem C | 引言重复“任意平凡 DG free algebra 非 Gorenstein”；最终 Theorem C 只处理 `n=2`。 |

## 被调用位置

在 TeX 源中搜索标签 `zerodiff` 得到：

1. 第 173 行：引言性总括；
2. 第 2574 行：命题标签定义；
3. 第 2595 行：Remark 6.3（误写成 `Theorem`）；

未发现 Theorem 6.6 的证明把 Proposition 6.2 用于 `n=1`。Theorem 6.6 固定 `n=2`，所以本次低维错误本身不破坏其“零微分二生成元”分支；该定理仍受第 4--5 节其他已记录问题约束。

## 视觉核验结果

第 24 页 PNG 与 TeX 一致：命题中没有 `n>=2`；最后一行确实从
`H^0(Hom_A(F,A)) = direct_sum_i k(Sigma e_{y_i})*`
直接跳到“not Gorenstein”。这不是 OCR 或源码抽取造成的遗漏。
