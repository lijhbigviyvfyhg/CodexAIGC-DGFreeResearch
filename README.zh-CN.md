# Mao–Lu DG free algebra formalization

[English](README.md) | **简体中文**

**这是 Mao–Lu（X.-F. Mao 与 R.-K. Lu）论文《Derived equivalences of DG algebras are not governed by their cohomology rings》的 Lean 4 形式化工程。**

论文：[arXiv:2508.17574v1](https://arxiv.org/abs/2508.17574v1)。本仓库将本机 phase1–phase59 及论文陈述包的完整源码整理成一个固定依赖的工程，保留实际 DG 代数、上同调、半自由分解、Ext、导出范畴及双模基础。

**主反例的形式证明已完成；整篇论文各编号命题的全部证明尚未完成。** 原始代数的两项 DPic 计算以及 Proposition 4.1 的完整证明仍有缺口。`def … : Prop` 表示已写出陈述，不能单凭类型检查视为已证明。

## 结果与完成情况

| 论文结果 | 当前范围 | 状态 |
|---|---|---|
| Proposition 2.1 | A₁ 的实际上同调分次代数及生成元对应 | 已有证明 |
| Proposition 2.2 | Koszul、零维 Calabi–Yau 等分项已证明；原始 DPic 群完整计算待补 | 部分完成 |
| Proposition 3.1 | A₂ 的实际上同调分次代数及生成元对应 | 已有证明 |
| Proposition 3.2 | Koszul、零维 Calabi–Yau 等分项已证明；原始 DPic 群完整计算待补 | 部分完成 |
| Proposition 4.1 | 矩阵群模型及整数直积不同构已证明；原始 DPic 比较仍待补 | 部分完成 |
| 第 4 节主反例 | 相同底分次代数、分次同构的上同调代数、无加性且相容整数平移的导出等价 | 已有无条件证明 |
| 后续 phase51–58 | 实际 Ext-DPic 核、双对偶恢复与核函数单射等部分结果 | 按分项验收 |
| phase59 | 显式自同构提升等最新工作源码 | 未有正式完整验收 |

主反例入口：[`MaoLuDerivedObstruction.paper_counterexample`](formalization/MaoLuDerivedObstruction/PaperCounterexample.lean)。它直接给出论文反例，不假设尚未完成的原始 DPic 计算。完整编号陈述接口见 [`MaoLuPaperStatements.lean`](formalization/MaoLuPaperStatements.lean)。

这里的“无条件”指不以尚未完成的 DPic 计算为前提；底域仍满足论文的假设。

## 构建

环境固定为 **Lean 4.22.0** 与 Mathlib **`79e94a093aff4a60fb1b1f92d9681e407124c2ca`**。

```sh
git clone https://github.com/lijhbigviyvfyhg/CodexAIGC-DGFreeResearch.git
cd CodexAIGC-DGFreeResearch/formalization
lake exe cache get
lake build DGFreeFormalization
lake env lean --trust=0 Verification/Paper.lean
```

默认入口汇集主反例及论文陈述。`lake build MaoLuKernelRecovery` 可继续构建 phase58 的已验收部分结果；`MaoLuExplicitLifts` 是 phase59 工作入口，单独保留，未提升为完成状态。依赖不需要原机器的 package-overrides.json，完整方法见 [BUILD.md](docs/BUILD.md)。

本次已重编译主反例及相关入口的 5 个源模块，并通过 `--trust=0` 的主结论及声明/公理审计；两个主结论只依赖 `propext`、`Classical.choice`、`Quot.sound`。此次复用匹配的已编译依赖，并非完整冷构建。详见 [本次重放记录](evidence/publication-replay.json)。

## 代码与关系

- [阶段导航](docs/STAGES.md)与 [证明状态](docs/PROOF_STATUS.md)。
- [源码来源与哈希](data/source-provenance.json)、[模块导入关系](data/import-relations.json)。
- [历史覆盖记录](data/paper-coverage.json)和 [验证证据](evidence/README.md)。
- [旧研究材料归档](archive/research-session-010)：保留重整前的研究快照，不参与当前论文工程构建。

本次整理将不同阶段的同名同内容源码合并，保留模块名和证明正文，去除默认目录中的缓存、重复副本、管理回执和临时打包产物。旧研究材料移入单独目录；原 Git 历史保留。论文 PDF、TeX、Mathlib 源码与编译缓存不随本形式化工程重新分发。

原创形式化代码及本次整理资料按 [MIT License](LICENSE) 公开。论文的作者署名、数学论证与第三方依赖各自保留其权利和归属，见 [NOTICE.md](NOTICE.md)。
