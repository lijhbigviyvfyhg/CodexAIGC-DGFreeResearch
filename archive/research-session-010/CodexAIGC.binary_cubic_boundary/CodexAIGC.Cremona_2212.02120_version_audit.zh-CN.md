# Cremona `arXiv:2212.02120` v1--v4 版本审计

## 审计范围

本文只核对 J. E. Cremona, *On the equivalence of binary cubic forms* 的
arXiv 原始版本。官方记录显示：v1 提交于 2022-12-05，共 13 页；当前
v4 修订于 2026-07-07，共 14 页，摘要与主定理仍明确假设
`char(K) != 2,3`。本项目的正式引用固定为
[arXiv:2212.02120v4](https://arxiv.org/abs/2212.02120v4)，同时保留 v1
以便追踪公式变化。

本地核对材料：

- `CodexAIGC.literature/CodexAIGC.papers/CodexAIGC.2212.02120v1.pdf`；
- `CodexAIGC.literature/CodexAIGC.papers/CodexAIGC.2212.02120v4.pdf`；
- 两版 arXiv TeX 源；
- 两版 layout-preserving 文本；
- v1、v4 物理第 4 页的独立渲染图。

## 与本项目直接相关的稳定内容

两版都采用 twisted action

\[
g^M(X,Y)=\det(M)^{-1}g((X,Y)M).
\]

两版的核心目标没有改变：在 `char(K) != 2,3` 下，以 Cardano invariant
或 bicovariant 的双线性因子判定 `SL_2(K)`、twisted `GL_2(K)` 等价，
并研究单个非退化 cubic 的自同构群。v4 的 Theorem 18 给出的
projective/twisted 自同构群仍是三个几何根的 Galois 像在 `S_3` 中的
centralizer。

因此本项目可安全引用 v4 来支持：作用约定、fixed-discriminant Cardano
判据、以及 squarefree 层稳定子的 Galois 四分表。Cremona 并不声称处理
`char 2` 或 `char 3`，也不直接给出本项目 `Gamma^3(V)` 在特征 3 的轨道。

## v4 中应优先采用的改动

| 项目 | v1（物理第 4 页） | v4（物理第 4 页） | 本项目处理 |
|---|---|---|---|
| Hessian covariance | `H(g^M)=det(M) H(g)^M` | `H(g^M)=H(g)^M` | 固定引用 v4；v4 脚注说明 quadratic Hessian 的变量作用是 untwisted |
| cubic covariant | `G(g^M)=det(M)G(g)^M` | 同左 | 无变化 |
| discriminant | `Delta(g^M)=det(M)^2 Delta(g)` | 同左 | 无变化 |
| `Res(g,G)` | `Delta^3`，只说差一个绝对常数 | `8 Delta^3` | 使用 v4 的常数 `8` |
| 篇幅 | 13 页 | 14 页 | 归档时分别记录 |
| 编号 | 分节编号，如 Theorem 1.1、5.3 | 连续编号，如 Theorem 1、18 | 所有页码/定理号以 v4 为准 |

Hessian 一行不是纯排版差异：v1 源码确实含额外的 `det(M)`，v4 源码与
渲染 PDF 均已删去该因子。后续计算若混用两版，会在非 `SL_2` 变换下
产生错误的权重。

## 其他版本边界

v4 增加或扩充了与 cubic extensions、Delone--Faddeev 对应及算术应用
有关的说明，并更新了交叉引用和文献编号。主 Cardano 分类结论未因这些
编辑性扩充而改变。为避免将 v4 的连续编号误套到 v1：

- 当前引用写 `v4, Theorem 18`，不写无版本的 `Theorem 5.3`；
- 当前引用写 `v4, p. 4` 的 covariance/resultant 公式；
- 若只陈述论文整体范围，可写无版本 arXiv ID，但复算必须固定 v4。

## 对 `rank(W)=0` 分类的使用边界

Cremona 的 `char != 2,3` 限制是其 Hessian/Cardano 方法的范围，不是
`Gamma^3(V) -> Sym^3(V)` 成为同构的最弱条件。后者只要求 `char != 3`。
因此：

1. `char != 2,3`：可直接用 Cremona 的 twisted-action 结果；
2. `char 2`：本项目改用 Delone--Faddeev/cubic-algebra 对应，不外推
   Cremona 的 Cardano 证明；
3. `char 3`：ordinary binary cubic 丢掉 mixed divided-power 坐标，
   Cremona 的结论不可用于完整 rank-zero tensor。

## 可复核指纹

- v1 PDF SHA-256:
  `e63e815323693db678ba75ea306cdfd3264d183347c003eac2438fc1724a0890`；
- v4 PDF SHA-256:
  `b81d996a25567f33d13e855ab77e13c2e4d7c3815800b86ab14638b9bc169ed4`。

以上差异由 arXiv 官方元数据、两版 PDF 的物理第 4 页和两版 TeX 源三重
核对，不依赖二手综述。
