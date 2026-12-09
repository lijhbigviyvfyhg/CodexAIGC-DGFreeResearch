# arXiv:1711.01156v1 定向阅读记录

> 状态更新（2026-08-26）：本文件保留 Session 002 的定向核验历史；20/20 页全文审计现已完成。新的逐页记录见 `CodexAIGC.1711.01156v1.page_by_page.zh-CN.md`，定理依赖与错误传播见 `CodexAIGC.1711.01156v1.theorem_dependency.zh-CN.md`。下文“不是全文已读”的措辞只描述当时的 Session 002，不再代表当前数据库状态。

## 书目信息

- 题目：*DG polynomial algebras and their homological properties*
- 作者：X.-F. Mao、X.-D. Gao、Y.-N. Yang、J.-H. Chen
- arXiv：<https://arxiv.org/abs/1711.01156v1>
- 日期：2017-11-03
- DOI：`10.1007/s11425-017-9182-1`
- 本地 PDF：`CodexAIGC.papers/CodexAIGC.1711.01156v1.pdf`
- PDF SHA-256：`252CFEE6CDF2DBC35E48F89D649837F50D3C6C138EE95B25D3549A87C317F32F`

## 本 session 的阅读范围

本次是围绕 arXiv:1805.02001v1 Remark 6.3 的定向 source verification，
不是对 20 页全文已读的声明。已核对：

1. arXiv 元数据与 abstract；
2. PDF 第 16 页 Theorem 6.4 的陈述和证明起点；
3. PDF 第 19 页证明结尾及 Corollary 6.5；
4. 论文的 graded opposite 与 Calabi--Yau 定义约定。

## 与当前错误审计直接相关的结果

论文明确把 DG opposite 的乘法定义为

```text
a *_op b = (-1)^(|a||b|) b a.
```

所以当前 rank-one 双模计算采用 graded opposite 并非额外假设。

Theorem 6.4 断言：若 connected cochain DG algebra 的上同调是由 `m` 个
central、degree-one cocycles 生成的 polynomial algebra，则该 DG algebra
Koszul、homologically smooth、Gorenstein，并且当且仅当 `m` 为奇数时是
**0-Calabi--Yau**。PDF 第 19 页的 Corollary 6.5 将此直接应用于零微分 DG
polynomial algebra。

当 `m=1` 时，`k<x>` 与 `k[x]` 作为只有一个字母的结合代数相同。因此这篇被
目标论文自己引用的原始文献，已经判定 `T_k(x), |x|=1,d=0` 是
0-Calabi--Yau；这与我们独立得到的 `RHom_{A^e}(A,A^e) ~= A` 完全一致，
并直接反驳目标论文 Remark 6.3 的无条件“not Calabi--Yau”表述。

## 证据边界

- 该外部论文只作为交叉校准；当前结论的主证据仍是
  `../CodexAIGC.prop62_audit/CodexAIGC.remark63_rank_one_cy.zh-CN.md`
  中的显式半自由双模分解。
- 本记录没有审计 arXiv:1711.01156v1 的全部分类和全部证明。
- Session 002 当时把 `papers.json` 状态记为 `already_downloaded`；Session
  003 完成全文审计后已升级为 `already_read`。全文复算同时发现
  Proposition 5.1 把二次 Veronese 子环误判为自由多项式环，故本定向记录
  只能支持 rank-one 零微分结论，不能替代新审计对全篇结论的有效性分层。
