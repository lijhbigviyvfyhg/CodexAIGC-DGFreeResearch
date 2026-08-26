# F₂ 上 profile (1,1,2) 的 coproduct 分解穷举

## 结论

- 冻结全集：1096 个平方零微分、80 个 DG-同构轨道。
- proper factor profiles：`(1)` 有 2 类，`(2)` 有 1 类，`(1,1)` 有 8 类，`(1,2)` 有 7 类。
- 两种且仅有的非平凡 profile 切分（忽略因子次序）是 `(1)+(1,2)` 与 `(1,1)+(2)`。
- 全部 block-sum 见证共 22 个，落在 18 个可分解的 `(1,1,2)` 轨道上；其余 62 个轨道是 coproduct-不可分解的。
- 将 proper factors 递归拆到不可分解因子以后，出现不同因子多重集的目标轨道数为 **0**。

因此，在列出的五个 profiles 内，coproduct 分解的不可分解因子多重集是唯一的；这同时排除了等式两端总 profile 为 `(1,1,2)` 的 cancellation 反例。它是穷举定理，不是一般 weighted DG free algebra 的 Krull–Schmidt 定理。

## 完备性说明

对 tensor DG algebra，`Q(A)=A_+/(A_+)²` 的分次维数在 coproduct 下相加。因此任何 `(1,1,2)` 的非平凡 coproduct 分解必定诱导上述两种 profile 切分之一。程序分别穷举 proper profiles 的所有平方零微分并除以其完整分次自同构群，再把每一个因子对 block-embed 到 `(1,1,2)`，最后用冻结实现的完整 96 元三角自同构群归约。这不是仅用同调或秩不变量筛选，而是逐轨道比较。

## 复现

```powershell
python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.coproduct_structure\CodexAIGC.enumerate_f2_coproduct_factorizations.py"
python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.coproduct_structure\CodexAIGC.enumerate_f2_coproduct_factorizations.py" --check-only
```

机器可读明细写在 `CodexAIGC.f2_coproduct_factorizations.json`。
