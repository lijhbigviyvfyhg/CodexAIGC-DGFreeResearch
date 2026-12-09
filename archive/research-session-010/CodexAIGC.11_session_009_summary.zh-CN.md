# Session 009：Koszul 形式化、full-DG inertia、Q005 与一般取消律窗口

日期：2026-08-26

本 session 只集成已经冻结并通过独立终审的结果；没有修改任何冻结包或外部
Rethlas 目录。最终纳入的五个结果及证据 manifest 为：

| ID | 主题 | manifest SHA256 |
|---|---|---|
| R050 | arbitrary-ring Koszul sparse Lean | `f2c5ce1feef2ef76968bd2c51ba661ced8bcd866d8ffaa55d168b96fdcb4f5a4` |
| R051 | Rethlas Session-8 隔离工作流审计 | `1398ee6e2ff0d4c69bfb46aa528d643df0815ccea4d5abec9dcf6366b57acdf0` |
| R052 | corrected full-DG / small-characteristic inertia | `6d94e0251154ee2a42c3e81b7ccb08d37c48aa397ae190cd6db76f6645a46653` |
| R053 | Q005 affine/projective moduli boundary | `764931e2320426c582ae8e239f11d5704429e2956709e27118392c9300f9c0ee` |
| R054 | 83-profile general cancellation window | `f503905d15e90bd14ce8cc0834a97580426ded932be664b9b9ca17bef90e2c56` |

## 1. R050：任意系数环上的 Koszul sparse derivation

令 letters 带 Boolean parity；自然数分次通过 `natParity` 化为 parity。
coefficientwise equality 与 generator-to-global square-zero 定理显式要求
`[DecidableEq Letter]`；对任意 letter type，可在 `classical` section 中用
`Classical.decEq Letter` 提供该实例。对任意显式 `CoeffRing R` 和有限 sparse
generator map，Lean 递归构造 word differential 并证明

\[
d(uv)=d(u)v+(-1)^{|u|}u\,d(v).
\]

该公式扩张到任意有限、可非齐次 sparse polynomial 的 coefficientwise
Leibniz 公式。若 generator map 是 odd-homogeneous，则

\[
\boxed{d^2(uv)=d^2(u)v+u\,d^2(v),}
\]

因而 generatorwise square-zero 推广到每个 word 和每个有限 sparse
polynomial。这解除了 Q003 先前的 \(\mathbf F_2\)-only 系数边界。

边界保持明确：该包不构造 coefficientwise quotient type，不证明 tensor
algebra 的 categorical universal property，不形式化 DG category、ambient
conjugation、infinite series 或 80-orbit quotient；`CoeffRing` 也是自包含的
显式假设接口，而不是 Mathlib ring hierarchy。Lean 4.31 两阶段 quoted-import
均通过，无 `sorry`、`admit`、自定义 `axiom` 或 `unsafe` 声明；标准 kernel
依赖被逐项记录。

评级：重要性 \(5/5\)，相关性 \(5/5\)，状态 VERIFIED。

## 2. R051：真实 Rethlas 工作流及有限压力证据

本 session 明确区分工作流和基础模型：Rethlas 是本地 repository 中的
generation/verification workflow；两端实际配置为 `gpt-5.6-sol`、reasoning
effort `max`，不是一个可独立选择的 `rethlas` 模型。

四个被采信的 verifier run 是：

| 用途 | run ID | verdict | critical errors / gaps |
|---|---|---|---:|
| R048 冻结源 | `20260826T003221Z_f70e91ea3d41` | `correct` | 0 / 0 |
| R049 冻结源 | `20260826T003259Z_d65a71d06a1d` | `correct` | 0 / 0 |
| R049 clean 生成稿 | `20260826T005259Z_8376915ca7be` | `correct` | 0 / 0 |
| R048 TeX-clean 生成稿 | `20260826T005705Z_f70e91ea3d41` | `correct` | 0 / 0 |

三个 Windows 工程 run 在产生数学 verdict 前失败，全部排除；R048 原生生成稿
含 11 个裸 TeX 命令 token，其自动 verdict 也排除，只采用保持原稿并另建的
clean rerun。每个有效 run 都绑定完整 statement/proof/verification SHA；
generation blueprint 与 verifier JSON 属于两个不共址的输出契约。

新增 reduced-tensor \(\mathbf F_2\) 压力表还纠正了一个计数口径：脚本先以
\(K/\ker q\) 替换 \(K\) 时得到的是注入 image-rank 层，不能冒充固定原始
\(\dim K=2\) 的全体。

| tensor order / \(\dim X\) | 注入 rank 2：orbits / decomposable | 固定 \(\dim K=2\)：orbits / decomposable |
|---|---:|---:|
| 2 / 3 | 322 / 14 | 334 / 26 |
| 3 / 2 | 1,884 / 1 | 1,936 / 53 |

四个口径的 atom-multiset ambiguity 都为零。R049 非标量 profiles
`(2,1,1)`、`(1,2,1)`、`(1,1,2)` 的 states/orbits 分别为 74/13、
64/15、30/9；这些只作为有限压力证据。

评级：重要性 \(4/5\)，相关性 \(4/5\)，最终隔离审计
`ACCEPT`、P0=P1=P2=P3=0。

## 3. R052：历史化 R047 并恢复完整 DG 群

R047 没有被静默覆盖，而是保留为历史记录：其 effective \(H\)-stabilizer
方程和小特征群概形表仍有效，central \(K\) split 也对
translation-rigidified linear group \(G_0\) 有效；但它曾把 \(G_0\) 误当作
full DG group，进而错误声称 full stabilizer 和 full quotient stack 为直积。

正确的三层群是

\[
H=GL(V),\qquad
G_0=GL(V)\times\mathbb G_m,qquad
\widetilde G=T_2\rtimes G_0,\qquad
T_2=V^{\otimes2}\simeq\mathbb G_a^4.
\]

线性刚化层满足

\[
1\to K\to G_0\to H\to1,\qquad
K=\{(tI_2,t^{-3})\}\simeq\mathbb G_m,
\]

并且 \(G_0\simeq K\times H\)。但 \(K\) 对 quadratic translations 的作用
为 weight \(-1\)，所以 full kernel 是非中心半直积

\[
N=T_2\rtimes K.
\]

因此

\[
\boxed{[X/\widetilde G]\longrightarrow[X/H]
\text{ 是 relative }BN\text{-gerbe},}
\]

而不是 fixed classifying stacks 的直积。完整 inertia 为

\[
\boxed{
\operatorname{Stab}_{\widetilde G}(T)
=T_2\rtimes(K\times\operatorname{Stab}_H(T)).}
\]

每个 full stabilizer 都含正规幺幂子群 \(\mathbb G_a^4\)，所以 full affine
stack 在任意特征都既不 good 也不 adequate；每个非空 full semistable
stack 不 good。R053 进一步证明其也不 adequate。

评级：重要性 \(5/5\)，相关性 \(5/5\)，状态 PROVED。

## 4. R053：Q005 已解部分与严格开放边界

令 \(X=\Gamma^3(k^2)\)，\(H=GL_2\) 以 twisted action 有效作用。scalar
weight 立即给出

\[
\boxed{k[X]^H=k.}
\]

有效 \(H\) 与线性刚化 \(G_0\) 的 affine quotient 在任意特征 adequate，
且恰在特征零 good；full-DG affine 与 semistable stacks 在任意特征都既不
good 也不 adequate。三种 affine stack 都没有 locally separated
algebraic-space coarse moduli space，但这里不外推到任意
non-locally-separated target。

去掉原点并射影化得到

\[
[X^\times/H]\simeq[\mathbf P(X)/PGL_2].
\]

完整 \(SL_2\) invariant rings 是

\[
k[\Delta]\quad(\operatorname{char}k\ne2,3),
\]

\[
k[J],\quad J=AD+BC,\quad\Delta=J^2
\quad(\operatorname{char}k=2),
\]

以及

\[
k[F],\quad F=AC^3+B^3D+A^2D^2
\quad(\operatorname{char}k=3).
\]

相应 `Proj` 均为一点，但该点只记录 orbit-closure equivalence，不抹去
strict rational orbits、torsors 或 inertia。semistable rigidified stacks
在特征非二三、二、三时分别是相应的 \(BS_3\)、\(BS_3\) 与
\(B(\mu_3\rtimes\mu_2)\)，并具有包内列出的精确 good/adequate 边界。

本 session 将四篇已逐节核验的 primary papers 纳入根数据库：Alper 的
good moduli 与 adequate moduli 两篇论文、AOV 的 tame stacks 原论文及其
corrigendum。本地路径统一加
`CodexAIGC.q005_affine_moduli/` 前缀，避免根数据库出现不可解析的包内相对
路径。

Q005 仍开放且只开放于：

1. 任意 non-locally-separated target 的怪异 coarse moduli；
2. unstable strata 的 adequate/good 分层拼接；
3. imperfect characteristic three 非有理 stabilizer gerbe 的完整 descent；
4. quotient-stack strata 与 DG coproduct decomposition 的函子化联系。

评级：重要性 \(5/5\)，相关性 \(5/5\)，状态 PROVED。

## 5. R054：83-profile 一般支持有限窗口

在 \(\mathbf F_2\) 上完全遍历两个窗口：

1. 权重在 \(\{2,3,4,5\}\)，总 generators 不超过 4，参数位不超过 16；
2. 恰有一个 degree-one generator，总 generators 不超过 3，其他权重在
   \(\{2,3,4,5\}\)，参数位不超过 20。

该并集对 767 个 proper-subprofile checks 封闭。第一个 ambient box 中只有
`(2,2,2,5)` 因 27 参数位超过 cutoff；它没有被抽样，也没有被结论覆盖。

| 项目 | 数值 |
|---|---:|
| nonempty profiles | 83 |
| raw derivations | 1,233,732 |
| square-zero differentials | 87,647 |
| strict orbits | 7,181 |
| atomic / decomposable | 6,687 / 494 |
| decomposition witness rows | 739 |
| ambiguous atom multisets | 0 |
| fixed-common-factor maps | 910 |
| source-class evaluations | 1,458 |
| cancellation collisions | 0 |

完整 graded triangular group 被逐 profile 使用；尤其 `(2,4,5)` 中必须包含

\[
b\longmapsto b+a^2.
\]

它把 \(dc=ab\) 与 \(dc=ab+a^3\) 置于同一 strict orbit。两个最小新 support
有显式原子代表：`(2,3,5)` 的唯一原子是

\[
dc=a^3+b^2,
\]

而 `(2,4,5)` 的四个原子可取

\[
dc=ab,\quad dc=ba,\quad dc=ab+ba,\quad dc=a^3+ab+ba.
\]

独立实现不 import 主实现，逐项复核全部 7,181 orbit records、739 witness
rows、910 map rows 和 1,458 evaluations。primary mathematical payload SHA
为 `812ff968789944c15621d43f5bfa33a4ac028300bde95ad0fcf5ced69add62ec`，
共同 round-trip-stable comparison SHA 为
`c32312dcb732fb1525ceb3ddc51d8f8165a506926781aae34f110f3539528f14`。

量词只覆盖冻结 window、已列 profile splits 和固定的 window 内公共因子；
它不外推到一般 weighted cancellation。它也不覆盖 `(2,2,2,5)`、两个或更多
degree-one generators 的其他 mixed profiles、含 degree one 的四生成元
profiles、权重大于 5、其他域或弱同构。`(1,1,3)` 不在此包重算；R028 已由
独立包精确处理其 17 个有限 stabilization maps，而 R054 replay 不依赖它。

评级：重要性 \(4/5\)，相关性 \(4/5\)，最终独立终审
`ACCEPT`、P0=P1=P2=P3=0。

## 6. 问题同步

- Q002：标准、linearizable、generator-separated 和每个固定三层 family
  已有定理；R054 扩大了无反例有限窗口，但一般 weighted cancellation 仍 open。
- Q003：arbitrary coefficient/Koszul raw sparse propagation 已由 R050 解决；
  quotient tensor universal property、DG category/conjugation、标准 ring hierarchy、
  full integer grading 与 80-orbit formalization 仍 open。
- Q005：只保留第 4 节列出的四个 global boundary，不再把已经证明的 affine、
  semistable 或 locally-separated coarse 结论写成开放问题。

## 7. Replay

从项目根目录运行：

~~~powershell
python .\CodexAIGC.smallchar_rankzero_inertia\CodexAIGC.verify_smallchar_rankzero_inertia.py --check-only
python .\CodexAIGC.smallchar_rankzero_inertia\CodexAIGC.verify_smallchar_rankzero_inertia_independent.py --check-only
python .\CodexAIGC.q005_affine_moduli\CodexAIGC.verify_q005_affine_moduli.py --check-only
python .\CodexAIGC.general_cancellation_counterexample\CodexAIGC.enumerate_general_cancellation.py --check-only
python .\CodexAIGC.general_cancellation_counterexample\CodexAIGC.verify_general_cancellation_independent.py --check-only
python .\CodexAIGC.weighted_three_layer_nm\CodexAIGC.enumerate_three_layer_n3_f2.py --check-only
python .\CodexAIGC.weighted_three_layer_nm\CodexAIGC.verify_three_layer_n3_literal.py --check-only
python .\CodexAIGC.m2_three_layer_boundary\CodexAIGC.enumerate_m2_boundary.py --check-only
python .\CodexAIGC.m2_three_layer_boundary\CodexAIGC.verify_m2_boundary_literal.py --check-only
python .\CodexAIGC.init_database.py
~~~

R050 的两阶段 Lean 4.31 命令记录在
`CodexAIGC.lean_koszul_arbitrary/CodexAIGC.README.md`；编译产物写入临时目录，
不改冻结包。

## 8. 数据库与下一步

本 session 新增 R050--R054、九条 experiment records、四篇 Q005 primary
papers、精确 dependencies 与 `SESSION-RESEARCH-009`；R047 改为
`superseded` 的历史记录。Q002/Q003/Q004/Q005 同步到上述边界。

最终根级终审又修复两处表述边界：第一，R050 现显式记录
`[DecidableEq Letter]`，并说明可由 classical `Classical.decEq` 提供；第二，
full-DG affine stack 的 locally-separated coarse 否定结论改由 relative
\(BN\)-gerbe 对 algebraic-space morphisms 的唯一下降传递到 \([X/H]\)，不再
把并不 adequate 的 full stack 直接套入 adequate-moduli universality。这两项
只修正根级定理面与 provenance，没有改动冻结包或其 manifest。

下一步优先级：

1. 搜索 R054 外的一般 weighted cancellation 边界，首先处理
   `(2,2,2,5)` 与其余含至少两个 degree-one generators 的 mixed profiles；
2. 完成 Q003 的 quotient/universal-property 和 80-orbit Lean packaging；
3. 推进 Q005 的 non-locally-separated coarse、unstable gluing、
   characteristic-three gerbe descent 与 coproduct functoriality。
