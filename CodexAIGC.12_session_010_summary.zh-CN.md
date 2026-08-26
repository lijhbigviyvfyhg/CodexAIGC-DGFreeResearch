# Session 010 研究摘要：27-bit census、Lean 商泛性质、可判定性边界与 Q005 全 categorical 前沿

## 0. 本轮定位

本轮把四个已经独立终审通过的冻结包并入长期根账本。它们分别推进数值分类、
Lean 形式化、算法边界与 rank-zero stack moduli；没有把有限计算外推为一般
weighted cancellation，也没有把弱等价不可判定性误写成 strict isomorphism 的负面
结论。

| 根结果 | 核心结论 | 重要性 | 相关性 | 状态 |
|---|---|---:|---:|---|
| R055 | `F_2` profile `(2,2,2,5)` 有 801,184 个 strict 轨道，其中 52 可分、801,132 原子 | 5/5 | 4/5 | 完整 census，独立终审 ACCEPT |
| R056 | Lean 中构造 coefficient quotient、显式非交换泛性质与下降后的平方零奇导子 | 5/5 | 5/5 | Lean 4.31 Core 验证，独立终审 ACCEPT |
| R057 | 有限域上有限正权 connected DG tensor algebra 的 strict graded isomorphism 可判定 | 5/5 | 5/5 | 证明完成，文献边界终审 ACCEPT |
| R058 | 三个 rank-zero quotient stack 对任意 algebraic-space target 的 categorical quotient 都是一点，且均无 coarse space | 5/5 | 5/5 | 证明完成，独立终审 ACCEPT |

本文件是 Session010 的根集成记录。四个主包均已通过独立终审；随后又冻结了
Anick 合法访问/桥接缺口审计，以及两次 Rethlas 冻结源 verifier 的原始 verdict。
最终数据库已写入真实 `ended_at`；同一冻结点随后用于 private GitHub 与精简 ZIP。

根集成编码卫生检查还修复了两处裸 `qquad` token：本摘要的 tensor-action 公式与
根 theorem 历史 R047 段各补回一个 TeX 反斜杠；数学内容不变。

## 1. R055：`F_2` profile `(2,2,2,5)` 的完整轨道 census

令三维空间 `V` 放在 weight 2，并令 `z` 放在 weight 5。次数直接强制

\[
d(V)=0,\qquad d(z)=\tau\in V^{\otimes3}.
\]

所有 `2^27` 个张量都自动给出平方零微分。weight 2/5 没有 nonlinear
translation，且 `F_2^times` 平凡，所以完整 strict 作用就是

\[
\tau\longmapsto P^{\otimes3}\tau,\qquad P\in GL_3(\mathbf F_2).
\]

完整结果为：

- strict 轨道总数：801,184；
- coproduct-可分解轨道：52；
- 原子轨道：801,132；
- essential-support 维数 `0,1,2,3` 的轨道数分别是 `1,1,50,801132`；
- 六张 capped degree-2 sphere stabilization map 含 59 个 source evaluation，
  collision 为零；
- 存在非零 full-support 的全群不动张量，27-bit code 为 `0x2888a0`。

主实现全扫 `2^27` 个状态；独立实现不导入主程序，而是生成 `GL_3(2)` 的全部
179 个子群，以固定空间和子群偏序恢复 stabilizer/orbit-size histogram，再独立
核对 support-2 层。包内只有完整 census、histogram 与逻辑 record stream 的
SHA256，没有保存可查询的 801,184 行代表表。

essential support `E(tau)` 是使 `tau in U^(tensor 3)` 的最小子空间。因而
`dim E(tau)<3` 当且仅当有 degree-2 sphere 可拆出。support `{2,5}` 本来已经满足
R045 的 generator-separated 假设，所以本结果是 R054 位数窗口之外的大型精确分类
与回归，不是首次证明该 support 的 cancellation，也不解决一般 Q002。

相应有限维变体是一个 two-color minimal `A_infinity` datum：三维输入、
一维输出，只允许 `m_3`。它不是普通三维结合代数，也不是允许三个 tensor leg
独立换基的 `GL_3^3` 分类。

冻结 manifest：
`072e75553da71ac3b27b5e04c3789489f2d0f11dcb64c3051102f736e4051596`。

## 2. R056：Lean quotient tensor algebra 与泛性质

R050 已证明 raw finite sparse words 上的任意系数 Koszul 奇导子。本轮的新包进一步
完成此前 Q003 的 quotient/universal-property 缺口：

1. 以“每个 word 的系数相同”为等价关系，构造 `TensorQuot R Letter`；
2. 证明 coefficient kernel 是乘法双边理想，因此 `0,+,-,*,1` 与中心标量映射
   全部良定义；
3. 对显式目标 `NCAlgebra R A` 与任意生成元像，构造唯一保持所有代数运算、标量
   和生成元的 `TensorHom`；
4. 把 raw `dPoly` 下降为 `quotientD`，证明 Koszul Leibniz；
5. 在 `OddGeneratorMap` 下，从商内生成元上的平方零推出全商上的 `d^2=0`。

所有 coefficient/quotient 定理显式要求 `[DecidableEq Letter]`。项目没有
`sorry`、`admit`、自定义 `axiom`、`unsafe` 或显式 `opaque`；kernel 报告只出现
标准的 `propext`、`Classical.choice`、`Quot.sound`。本包不用 Mathlib，因此它的
`NCAlgebra` 是足够的显式小接口，不冒充 Mathlib 的 `FreeAlgebra`、
`TensorAlgebra`、`RingHom`/`AlgHom` 层次。

Q003 尚余：标准库对象比较、完整整数分次、DG morphism/category、coproduct、
ambient conjugation，以及 80 轨道的有限证书。

冻结 manifest：
`bb541845cb5a8aaf1b98f99666a8bd961b398dd8f6cf0bbfe771548841bd0212`。

## 3. R057：strict isomorphism 与一般 semifree 不可判定性的边界

新的正面命题是：对任意有限域，给定两个有限生成、生成元权重严格为正的 connected
DG tensor algebras，strict degree-preserving DG isomorphism 是否存在可判定。

证明理由是：每个齐次分量有限，所有保持次数的生成元像可有限枚举；候选映射在
indecomposable quotient `A_+/(A_+)^2` 上可逆，当且仅当它按 weight 三角可逆。
weight `n` 的 decomposable 修正只用更低 weight 字母，因此逆映射可逐 weight 递归
构造。最后只需在有限生成元上检查 DG 方程。

这不处理 stable tame、quasi-isomorphism 或 derived Morita equivalence。文献审计
明确记录：

- Manolescu--Rozenblyum 2605.08122v1 的一般 undecidability 归约使用 degree-0
  生成元以及边界等于 `1`、`d(z)=x-1` 之类构造；
- Rivera 2607.09667v3 明确把 `A_0=R` 的 connected nonnegative homological
  quasi/Morita 判定列为开放；改号后是 nonpositive cochain，不等于本项目的
  positive cochain；
- 2605.08122v1（6 页）、2607.09667v3（2 页）、1512.03570v1（15 页）已经
  逐页阅读并摘要；
- 1612.04801v5 与 1910.08455v4 已下载但未逐页阅读；
- Anick 1985 的官方页无摘要且可定位的全文入口受限。补充访问审计没有绕过
  JSTOR、ResearchGate 或 Internet Archive 的访问控制；MathOverflow 上归于
  Anick Theorem 3.3 的内容被降为二手 B- 线索。有效有限模型、quasi-isomorphism
  双向反射和 Morita 反射三座桥均未闭合，故只能登记
  `OPEN-ANICK-CONNECTED-BRIDGE`，不能登记 connected associative-DGA 负定理。

冻结 manifest：
`dec295ec4bf122ed35a5036af0fec240ecdee44818597d7bf5ebe0a8969a7371`。

## 4. R058：Q005 的 arbitrary-target categorical 与 coarse 终点

一般收缩定理如下。若 affine finite-type group scheme `Q` 作用于 finite-type
algebraic space `Y`，一参数子群延拓到 `A^1` monoid action，并把整个 `Y` 收缩到
同一个 `k`-点，则在相应 locally noetherian 假设下

\[
[Y/Q]\to\operatorname{Spec}k
\]

对任意 algebraic-space target 都是 categorical。证明不从 adequate moduli 的
有限 target 范围外推，而是使用 `Theta=[A^1/G_m]`：辅助投影
`Theta x Y -> Y` 是 good moduli，Alper 的任意 target universality 可用于它；
比较 monoid action 的 `0/1` 截面，再沿 atlas 作 fppf descent，即知所有映射常值。

应用到 `X=Gamma^3(k^2)` 的 `H`、`G_0` 与完整 `Gtilde`，三种结构映射对任意
algebraic spaces 都 universal。因此：

- 三个 categorical quotient 在任意特征都是 `Spec k`；
- 三者都不存在任何 algebraic-space coarse moduli，不再保留
  non-locally-separated loophole；
- fppf gerbe 拉回对 algebraic-space-valued Hom 给出双射；
- semistable 与 unstable 不能被任何 algebraic-space map 送到两个不同点；
- rigidified affine/nullcone 在任意特征 adequate、特征零 good；
- full affine、full unstable、full semistable 都不可能有 adequate/good moduli map。

imperfect characteristic three 的 C 部分只建立正确分层框架：stabilizer forms 属于
`H^1_fppf(Aut(S_1))`，pointed homogeneous stratum 的 strict rational orbits 属于
`H^1_fppf(S_T)`，只有无 rational object 的 nonneutral gerbe 才进入带 band 的
nonabelian `H^2`。当前参数 `T` 若为 `k`-rational，其 residual gerbe 是 neutral
`B S_T`，没有 `H^2` 存在障碍；纯不可分 cube-root cover 后仍可能需要平方根步骤。

尚未完成的是 `Aut(S_1)` 的显式 Hopf algebra、全部 cocycle 与 `H^1` 表、是否真实
出现无有理基点的 strata，以及这些数据同 DG coproduct 的函子关系。

冻结 manifest：
`084b948071b04407135bbfaaaf4babcef7f9f7df09cb8b6a3ea86b052c8234ca`。

## 5. 数据库与文献状态

根数据库按 title 幂等合并两个新文献 catalog：

- semifree boundary：3 篇 `already_read`、2 篇 `already_downloaded`、1 篇
  `download_failed`；
- Q005 frontier：本地 PDF 与 living/book references 分别保留各自真实状态；同题名
  的旧 Q005 记录被更深的 read-depth、claim boundary 和根可解析路径更新，而不是
  生成重复行。

数据库登记八个 replay/provenance experiment：`(2,2,2,5)` 主/独立两条链、Lean
quotient、semifree decidability boundary、Q005 frontier、Anick bridge 审计，以及
两条 Rethlas source-verifier run。F2 Rethlas run 返回 `correct`；Q005 run 原样返回
`wrong`，因为提交给 verifier 的 payload 没有包含两项已冻结上游计算。该负 verdict
不被改写成通过，也不是对正权收缩与 arbitrary-target categorical 核心的反例。

## 6. 下一步

1. Q002：寻找 R045、R048、R049 之外的 support；`(2,2,2,5)` 已不再是数值缺口。
2. Q003：对接标准 Lean algebra/category 层，并加入 DG coproduct 与 80-orbit 证书。
3. Q005：实际计算 `Aut(S_1)`、fppf cocycles/torsors/nonneutral gerbes，并研究 coproduct。
4. 文献：逐页读完 1612.04801v5、1910.08455v4；若未来出现合法全文入口，再审计
   Anick 1985 原文，而不是重复尝试受限下载。
5. 弱等价边界：分别研究 connected nonnegative homological 与 positive cochain，
   不把二者或 strict/stable/quasi/Morita 混为同一问题。

## 7. 复现入口

```powershell
.\CodexAIGC.f2_2225_tensor_orbits\CodexAIGC.f2_2225_tensor_orbits.exe --check-only --output .\CodexAIGC.f2_2225_tensor_orbits\CodexAIGC.f2_2225_tensor_orbits_certificate.json
python -B .\CodexAIGC.f2_2225_tensor_orbits\CodexAIGC.verify_f2_2225_independent.py --check-only
& .\CodexAIGC.lean_tensor_quotient\CodexAIGC.replay.ps1
python .\CodexAIGC.lean_tensor_quotient\CodexAIGC.qa.py
python .\CodexAIGC.semifree_undecidability_boundary\CodexAIGC.verify_decidability_boundary.py --check-only
python .\CodexAIGC.q005_frontier2\CodexAIGC.verify_frontier2.py --check-only --strict
python .\CodexAIGC.init_database.py
```
