# Session 003 综合研究摘要

日期：2026-08-26  
主题：从单个有限域表推进到统一 `(1,1,r)` 定理、全有限域计数公式与下一
个非标准 profile。

## 一、本 session 的新增主结果

### 1. `(1,1,r)` 的统一 minimal 分类

设 `A=T(U+ k z)`，`dim U=2`，`|U|=1`，`|z|=r>=2`。每个 minimal
微分唯一写成

\[
d(u)=q(u),\qquad d(z)=\tau+a z+(-1)^{r+1}z c.
\]

逐词 graded Leibniz 计算表明，平方零恰好等价于：`q` 共结合、`a,c`
对偶为两个有序 algebra characters、`tau` 是实际非幺 bar 复形中的
`(r+1)` 次 cocycle。三角换元 `z'=gamma z+h` 给出
`tau'=gamma tau-delta h`。因此 minimal 严格同构类为

\[
(B,\chi_L,\chi_R,[\tau]\in HH^{r+1}_{nu})
/(Aut(B)\times k^\times).
\]

当 `r>=3` 时所有微分自动 minimal，所以这已经是该 profile 的完整分类。
对应的高阶对象精确地是 graded dimension `2t^0+t^(1-r)` 的 minimal、
uncurved、nonunital `A_infinity` 结构，只有 `m_2,m_(r+1)` 可能非零；
degree-preserving 同构也自动只有 `F_1,F_r`，没有把它夸大成任意三维
`A_infinity` 代数分类。整数自由词验证器对 `2<=r<=8` 的符号、换元、
参数维数与群阶逐项通过。

### 2. `(1,1,2)` 在所有有限域上的闭式类数

零乘法二维代数块等价于对角作用

\[
GL_2(F_q)\times F_q^\times\curvearrowright U^{\otimes3}.
\]

按 `GL_2(F_q)` 的标量、Jordan、分裂半单、不可约半单四种有理共轭型做
Burnside 求和，得到含零轨道数

\[
N(q)=
\begin{cases}
q^4+q^3+4q^2+3q+6,&char(F_q)=2,\\
q^4+q^3+4q^2+4q+6,&char(F_q)=3,\\
q^4+q^3+4q^2+4q+7,&char(F_q)\ne2,3.
\end{cases}
\]

任意有限域上的二维结合非幺代数恰有八型。七个非零块的 minimal 贡献恒为
`5,2,4,4,5,5,1`，总和 26；两个 rank-one 类再贡献 2。因此总严格类数为

\[
\boxed{N(q)+28}.
\]

即特征 2、特征 3、其余特征三支分别为
`q^4+q^3+4q^2+3q+34`、`q^4+q^3+4q^2+4q+34`、
`q^4+q^3+4q^2+4q+35`。新实例：`F_4,F_8,F_9,F_11,F_13` 上分别有
430、4,922、7,684、16,535、31,521 类。

证明证书包含全部 17 个非零块 ordered-character 情形的整数 bar 矩阵
Smith 形；所有非零 invariant factor 都是 1，排除了小特征秩降。两个
etale 块由 separability 处理。第二实现真正构造了 `GF(4),GF(8),GF(9)`，
第三实现对 `q=2,3,5,7,11,13` 的每个 `(g,c)` 直接行消元八维张量立方矩阵。

### 3. `F_7`、`(1,1,2)` 的完整冻结表

精确结果为：

| 分层 | raw 平方零点 | 严格同构类 |
|---|---:|---:|
| minimal | 9,050,545 | 3,001 |
| nonminimal | 806,736 | 2 |
| total | 9,857,281 | 3,003 |

`7^8` 个 based 乘法中有 2,833 个结合乘法，形成八个 `GL_2(F_7)` 块；
minimal 贡献为 `2975,5,2,4,4,5,5,1`。零块 Burnside 和为
`35,985,600/12,096=2,975`。主分类器、独立 `7^8` 乘法枚举器和第二套
逐块 `HH^3`/Burnside 审计全部一致。没有假装执行九百余万 raw 点的内存
轨道闭包；该部分由已经证明的结构商和精确逐块轨道证书替代。

### 4. `F_2`、`(1,1,3)` 的第一个 `HH^4` 表

该 profile 有 28 个 Boolean 参数、62 个自然 `d^2` 槽，其中 56 个形式上
非零。结构分类由

\[
(B,\chi_L,\chi_R,[\tau]\in HH^4_{nu})/GL_2(F_2)
\]

给出。精确数值为：raw 平方零微分 70,432，先除三次平移后 65,656 个
对象，完整 1,536 阶三角群下 11,098 个严格类；Burnside 和为 17,046,528。
零乘法块单独贡献 11,072 类。

全部 proper-profile coproduct 给出 20 个 block witnesses，合并成 16 个
可分解类；其余 11,082 类不可分解。递归原子多重集歧义为 0，17 个固定
公共因子稳定化映射都单射。此结论只限总 profile `(1,1,3)`，没有外推一般
cancellation。独立 literal-word 实现检查了全部 70,432 个合法状态、全部
1,536 个 Burnside 元素、2,359,296 个群律有序对和 4,366,784 次 ANF 槽求值。

### 5. Lean 4 的完整 53 槽证书

新增 `CodexAIGC.Full53CoefficientSlots.lean`。它不把期望公式定义两遍后
用 `rfl`，而是构造稀疏 `F_2` 非交换词多项式、递归 `dWord` Leibniz 求导器
与 `dPoly` 线性延拓，再从 evaluator 推出全部 24+29 个系数公式。文件还
证明 12/29 个基词各自互异、53 槽互异、实际 `d^2` 支持被这些词穷尽，以及

\[
\text{generator-square-zero}\iff\text{all 53 slots vanish}.
\]

四个 Lean 文件都以 Lean 4.31.0、无 Mathlib 编译通过，且不含 `sorry`、
`admit`、`axiom`。边界仍是有限自由词坐标模型；无限 tensor algebra 的
universal property、DG 范畴和完整 80 轨道尚未形式化。

## 二、证书与主入口

- `CodexAIGC.profile_11r_framework/`：统一定理与整数符号核验。
- `CodexAIGC.zero_block_burnside/`：全有限域 PORC/总类公式。
- `CodexAIGC.f7_minimal_classification/`：`F_7` 三路精确证书。
- `CodexAIGC.f2_113_classification/`：`F_2,(1,1,3)` 双实现完整表。
- `CodexAIGC.lean/CodexAIGC.Full53CoefficientSlots.lean`：53 槽 Lean 定理。
- `CodexAIGC.02_classification_theorems.md`：整合后的主定理文档。
- `CodexAIGC.research.sqlite3`：结果、依赖、实验和 session 的结构化索引。

## 三、仍开放的主问题

1. 全有限域**类数**已经闭式化，但显式 separating invariants、无限域和非闭域
   的 orbit geometry 仍开放。
2. weighted coproduct 的一般 cancellation/Krull--Schmidt 仍开放；所有当前
   计算只是逐个有限窗口无反例。
3. 需要把四个有限坐标 Lean 证书提升为抽象无限 tensor-DG 定理，并形式化
   80 轨道有限判定。
4. 继续 `(1,1,r)` 的显式表与更一般 weighted higher-algebra normal forms。
5. 继续相关论文语料、完整阅读 arXiv:1711.01156v1，并审计目标论文剩余依赖。

本 session 形成的是一个新的可复现检查点，不是长程任务终点。
