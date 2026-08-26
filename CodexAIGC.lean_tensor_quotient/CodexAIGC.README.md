# Q003：系数商、自由非交换张量代数泛性质与奇导子下降

## 已形式化结论

本包在 Lean 4.31 Core 中导入冻结模块
`../CodexAIGC.lean_koszul_arbitrary/CodexAIGC.KoszulSparseDerivation.lean`，并完成该模块明确留下的 quotient / universal-property 缺口。没有导入 Mathlib。

主文件 `CodexAIGC.TensorQuotient.lean` 证明：

1. 对有限 sparse word polynomial，关系
   \(p\sim q\iff\forall w,\operatorname{coeff}_w(p)=\operatorname{coeff}_w(q)\)
   构成 `Setoid`；其商记为 `TensorQuot R Letter`。
2. coefficient-kernel 是 `mulPoly` 的双边理想。因此 raw list 上的
   \(0,+,-,\cdot,1\) 全部可下降，而不是仅凭 raw 结合律假设乘法良定义。
3. 商上证明了加法交换群律、乘法结合律与单位律、左右零律、左右分配律，以及中心标量映射
   \(R\to T_R(\texttt{Letter})\)。
4. `NCAlgebra R A` 显式列出任意目标的加法群、含幺结合乘法、分配律和中心标量映射假设。对任意
   `gen : Letter → A`，`tensorQuot_universal_property` 构造唯一保持
   \(0,1,+,-,\cdot\) 和标量的 `TensorHom`，且它把每个生成元送到 `gen`。
5. 求值下降并非 raw-list 桥接。`linearEval_extract_word` 抽出一个给定 word 的全部系数，
   `linearEval_zero_of_polyZero` 用严格缩短的有限支撑递归证明 coefficientwise-zero 多项式在任意目标中求值为零；由此 `linearEval_respects_polyEq` 才合法调用 quotient lift。
6. 冻结模块的 `dPoly` 已下降为 `quotientD`。已证明商上的加法性、标量线性、带 `quotientTwist` 的 Koszul Leibniz 公式，以及
   `quotientSquareZeroOnGenerators_iff`。
7. `quotientD_square_zero_of_generators` 以商内在的生成元平方零条件为假设，在 `OddGeneratorMap` 下证明所有商元素上 \(d^2=0\)。反向读取代表使用 `Quotient.exact`，没有把商相等静默替换成 raw list 相等。

这些结果严格针对自由**结合**非交换代数。它们没有把标准 free associative DG algebra 的对偶误称为交换代数，也没有声称已经解决 Q003 的 80-orbit 分类。

## 显式假设与逻辑边界

- 全部 quotient/coefficient 定理显式要求 `[DecidableEq Letter]`。本包没有在 `classical` section 中暗取 `Classical.decEq`。
- 系数满足冻结包的 `CoeffRing R`。这是一个作为定理参数传入的显式交换环恒等式结构，不是 Lean 全局公理。
- 目标满足显式 `NCAlgebra R A`；其标量像必须中心。该结构是本包的 Mathlib-free 充分接口，不冒充 Mathlib 的标准 `Algebra`/`FreeAlgebra` 层次。
- 没有 `sorry`、`admit`、自定义 `axiom` 声明、`unsafe` 或显式 `opaque` 声明。
- `#print axioms` 的实测结果如下：

| 定理 | Lean kernel dependencies |
|---|---|
| `polyEq_mulPoly` | `propext`, `Classical.choice`, `Quot.sound` |
| `quotient_mul_assoc` | `propext`, `Classical.choice`, `Quot.sound` |
| `quotient_left_distrib` | `propext`, `Classical.choice`, `Quot.sound` |
| `linearEval_respects_polyEq` | `propext` |
| `tensorQuot_universal_property` | `propext`, `Classical.choice`, `Quot.sound` |
| `dPoly_respects_polyEq` | `propext` |
| `quotientD_leibniz` | `propext`, `Classical.choice`, `Quot.sound` |
| `quotientSquareZeroOnGenerators_iff` | `propext`, `Quot.sound` |
| `quotientD_square_zero_of_generators` | `propext`, `Classical.choice`, `Quot.sound` |

这里的 `Classical.choice` 来自冻结包以“某输出 word 是否有 injective reword 原像”证明单词乘法保持 coefficient-kernel 的分支；`Quot.sound`/`Quotient.exact` 是商类型的标准逻辑边界。没有项目自定义公理。

## 可复现编译

在本目录运行：

```powershell
& .\CodexAIGC.replay.ps1
python .\CodexAIGC.qa.py
```

replay 的 Stage 1a 只读编译冻结依赖，Stage 1b 编译主模块，Stage 2 从单独的 `CodexAIGC.TensorQuotientAudit.lean` 以 quoted import 导入 `.olean`，执行 `#check` 与 `#print axioms`。临时 `.olean` 位于 `CodexAIGC.build/`，不属于冻结源清单。

冻结依赖绑定：

- `CodexAIGC.KoszulSparseDerivation.lean` SHA-256：`315216a9cf408658e513869a899b1b9716fd91265f9734b2ca95dc9089afe971`
- 依赖包 manifest SHA-256：`f2c5ce1feef2ef76968bd2c51ba661ced8bcd866d8ffaa55d168b96fdcb4f5a4`

## 尚未覆盖

- 未对接 Mathlib 的 `FreeAlgebra`、`TensorAlgebra`、`RingHom`/`AlgHom` 或范畴实例；本包证明的是等价的显式小接口泛性质。
- 未形式化无限级数、完备化、一般整数分次对象、DG-algebra 范畴或 coproduct 的范畴对象。
- 未证明 Q003 的 quotient tensor universal property 与某个外部标准实现之间的同构，也未处理 `(1,1,2)` 的 80 个轨道。
- `OddGeneratorMap` 仍是必要的 raw sparse homogeneous-support 假设；本包只证明它所定义的 `dPoly` 在 coefficient quotient 上良定义并平方零传播。
