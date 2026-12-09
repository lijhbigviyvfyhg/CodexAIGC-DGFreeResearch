# 任意有限 weighted profile 的严格 DG-同构轨道框架

## 1. 范围与结论等级

设 `k` 为任意域，

\[
V=\bigoplus_{n=1}^{N}V_n,\qquad m_n=\dim_kV_n<\infty,
\]

并令 `A=T(V)` 为带单位、connected、自由结合分次代数。微分采用
cochain 约定 `|d|=1`，同构指保持次数和单位的严格 DG-代数同构。

本文证明：固定有限 profile

\[
\mathbf m=(m_1,\ldots,m_N)
\]

以后，所有这类微分的严格同构分类是一个显式有限维二次代数簇（更准确地说，
任意域上的二次零点集）除以显式三角分次自同构群。有限域上，这给出必然终止的
有限轨道算法，并给出候选数、自同构群阶和方程槽数的闭式公式。

- **Proved**：第 2--7 节的结构定理。
- **Arithmetic-verified**：随附脚本对已完成的 `(1,1,2)`、`(1,2,2)`
  实验逐字计数作回归核验。
- **Open**：一般 weighted profile 的轨道商没有在此被化成有限维普通代数的
  经典同构分类；一般 Krull--Schmidt/cancellation 也没有由此自动得到。

## 2. weighted word 维数

记

\[
a_r=\dim_k A_r,\qquad a_0=1,qquad m_r=0\quad(r>N).
\]

按非空词的第一个字母分组，得到递推

\[
\boxed{a_r=\sum_{i=1}^{r}m_i a_{r-i}}\qquad(r\ge1).
\]

等价地，Hilbert 级数为

\[
\boxed{H_A(t)=\sum_{r\ge0}a_rt^r
=\frac{1}{1-\sum_{i=1}^{N}m_it^i}}.
\]

令 `D_r=(A_+^2)_r` 为次数 `r` 的 decomposable 词空间。tensor length
为 1 与至少为 2 的词线性无关，故

\[
A_r=V_r\oplus D_r,qquad
\boxed{\dim_kD_r=a_r-m_r}.
\]

## 3. 所有次数 (+1) 微分的有限参数空间

自由代数的 universal property 说明，次数 (+1) 的 graded derivation 由

\[
f_n=d|_{V_n}:V_n\longrightarrow A_{n+1}
\]

唯一决定；反之任意这组线性映射都唯一延拓为 graded derivation。因此所有候选
derivation 构成仿射空间

\[
\mathcal D_{\mathbf m}
=\prod_{n=1}^{N}\operatorname{Hom}_k(V_n,A_{n+1}),
\]

其维数为

\[
\boxed{M(\mathbf m)=\sum_{n=1}^{N}m_na_{n+1}}.
\]

若 `k=F_q`，候选 derivation 的精确个数是

\[
\boxed{q^{M(\mathbf m)}}.
\]

minimal 条件等价于每个 `f_n` 的 tensor-length-one 分量为零，即

\[
d(V_n)\subseteq D_{n+1}.
\]

故 minimal 候选参数空间（尚未施加 `d^2=0`）的维数是

\[
\boxed{M_{\min}(\mathbf m)
=\sum_{n=1}^{N}m_n(a_{n+1}-m_{n+1})}.
\]

## 4. `d^2=0` 是有限个二次自由词方程

对齐次 `a,b in A`，graded Leibniz rule 给出

\[
d^2(ab)=d^2(a)b+a\,d^2(b).
\]

两个含 `d(a)d(b)` 的交叉项符号相反；在特征 2 时它们成为两个相同项，仍因
`2=0` 消失。因此 `d^2` 是次数 `+2` 的 derivation，故

\[
\boxed{d^2=0\iff d^2|_V=0}.
\]

选定各 `V_n` 的基与 weighted free-word 基后，只需把

\[
d^2(v)\in A_{n+2}\qquad(v\text{ 为 }V_n\text{ 的基向量})
\]

逐词展开。每个系数是 `f_n` 的坐标中的齐次二次多项式。自然的方程槽总数是

\[
\boxed{E(\mathbf m)=\sum_{n=1}^{N}m_na_{n+2}}.
\]

这里“槽”是待比较的自由词系数；某些多项式可能恒为零或彼此相关，所以不声称
`E(m)` 是独立方程数。记共同零点集为

\[
\mathcal Z_{\mathbf m}(k)\subseteq\mathcal D_{\mathbf m}(k).
\]

## 5. 完整分次自同构群

### 定理 5.1（三角正规形）

每个保持次数的 graded algebra automorphism 唯一由下列数据给出：

\[
\boxed{
\phi(v)=P_nv+h_n(v)\quad(v\in V_n),
}
\]

其中

\[
P_n\in GL(V_n),\qquad
h_n\in\operatorname{Hom}_k(V_n,D_n).
\]

反之，任取这组 `P_n,h_n` 都得到一个分次代数自同构。

### 证明

任何分次代数同态由其在自由生成空间 `V` 上的值唯一决定。在
indecomposable quotient

\[
Q(A)=A_+/(A_+)^2\cong V
\]

上，自同构诱导每个次数上的可逆线性映射 `P_n`；剩余部分必落在 `D_n`，
于是得到唯一的 `h_n`。

反过来，注意次数 `n` 的 decomposable 词长度至少为 2，每个字母的正次数都
严格小于 `n`。因此可按生成元次数递增构造逆映射：次数 1 只需反演 `P_1`；
构造到次数 `n-1` 后，`h_n` 中只出现已经可以反解的较低次数生成元，再反演
`P_n` 即可。由自由性得到全代数上的双边逆。证毕。

记此群为 `G_m(k)`。它是一个三角代数群；作为参数集合，它与

\[
\prod_n GL(V_n)\times
\prod_n\operatorname{Hom}_k(V_n,D_n)
\]

双射。第二因子的群律因较低次数代入而一般不是逐坐标相加，因而这里不把它误写
成一个未经证明的直积。

若 `k=F_q`，唯一参数化立即给出

\[
\boxed{
|G_{\mathbf m}(\mathbb F_q)|
=\prod_{n=1}^{N}\left(
|GL_{m_n}(\mathbb F_q)|
q^{m_n(a_n-m_n)}\right)
}
\]

（约定 `GL_0` 的阶为 1），其中

\[
|GL_m(\mathbb F_q)|=\prod_{j=0}^{m-1}(q^m-q^j).
\]

## 6. 严格 DG-同构分类的统一轨道定理

群 `G_m(k)` 通过共轭作用于 derivation：

\[
\phi\cdot d=\phi d\phi^{-1}.
\]

共轭保持平方零条件，因此作用限制在 `\mathcal Z_{\mathbf m}(k)`。两个固定
profile 的 differential 给出严格 DG-同构的充要条件，正是它们位于同一共轭
轨道：任意 DG-同构忘掉 differential 后属于定理 5.1 的完整 graded
automorphism 群；反向则由共轭等式直接得到链映射条件。故

\[
\boxed{
\{\text{profile }\mathbf m\text{ 的严格 DG-同构类}\}
\cong \mathcal Z_{\mathbf m}(k)/G_{\mathbf m}(k).
}
\]

这是对任意有限 connected weighted profile 的一般分类归约。它不是说轨道商
总有一个简短的经典代数列表，而是把问题精确化为有限维、可验证的多项式轨道
问题。

### indecomposable differential 的第一层不变量

把 differential 投影到 `Q(A)=V`，得到次数 `+1` 的线性微分

\[
\bar d_n:V_n\longrightarrow V_{n+1}.
\]

`d^2=0` 蕴含 `\bar d^2=0`，而三角自同构在 quotient 上只留下
`\prod_n GL(V_n)` 的链复形换基。因此一般非 minimal 分类可先按有限维 graded
chain complex `(V,\bar d)` 分层，再处理 decomposable 高阶参数。
`(1,1,2)` 中 `\bar d` 的秩至多为 1，恰好产生 minimal/rank-one 两层。

## 7. coproduct 与有限 profile 的分解算法

在 connected unital tensor DG 代数范畴中，coproduct 是自由积：

\[
T(V)*_kT(W)\cong T(V\oplus W),
\]

且 differential 是两个 block 的和。因此 profile 可加：

\[
\mathbf m(A*B)=\mathbf m(A)+\mathbf m(B).
\]

固定有限域与目标 profile 后，可枚举每个 proper profile split
`\mathbf m=\mathbf r+\mathbf s`，形成所有较小轨道代表的 block sum，再取其在
`G_m` 下的轨道。一个目标类 decomposable 当且仅当它落入这些 block
sum 轨道之一。充要性的反向来自：任意自由积分解在 indecomposable quotient 上
给出 graded 直和，选取适配基后即成为标准 block split。

所以 fixed-profile decomposability、递归原子分解和 bounded cancellation 搜索
在有限域上都是有限算法。但不同 profile 的三角 correction 会混合 block 的
decomposable 词；本框架本身不推出一般 weighted Krull--Schmidt 或
cancellation。

## 8. 已完成 profile 的公式回归

### `(1,1,2)`，即 `m_1=2,m_2=1`

\[
a_2=2^2+1=5,\qquad a_3=2^3+2\cdot2\cdot1=12.
\]

因此

\[
M=2a_2+a_3=22.
\]

在 `\mathbb F_2` 上，

\[
|G|=|GL_2(2)|\,|GL_1(2)|\,2^{1(a_2-m_2)}
=6\cdot1\cdot2^4=96.
\]

这精确恢复已有的 22 位参数与 96 阶完整自同构群。

### `(1,2,2)`，即 `m_1=1,m_2=2`

\[
a_2=1^2+2=3,\qquad a_3=1+2+2=5,
\]

所以

\[
M=a_2+2a_3=13,
\]

且

\[
|G(\mathbb F_2)|=|GL_1(2)|\,|GL_2(2)|\,2^{2(a_2-m_2)}
=1\cdot6\cdot2^2=24.
\]

这精确恢复已有的 13 位候选与 24 阶群。

## 9. 研究评级与边界

- **重要性：5/5。** 它把任意有限 nonstandard connected profile 统一化为明确
  的二次零点集/三角群轨道问题，并给出可直接生成枚举器的规模公式。
- **与 `(1,1,2)` 的相关性：5/5。** 22 参数、53 个自然系数槽和 96 阶群都是
  统一公式的特例；同一框架直接控制下一批 profile 搜索。
- **尚未形式化进 Lean。** 当前证明是纸笔层面的自由代数 universal-property
  证明；Lean 包只覆盖标准反例和 `(1,1,2)` rank-one 的有限坐标部分。
- **不涉及 quasi-isomorphism 分类。** 全文只处理严格、degree-preserving DG
  algebra isomorphism。
