# Weighted tensor DG algebra 的可线性化子幺半群与分离权重 Krull--Schmidt

## 0. 范围与结论等级

固定任意域 \(k\)。对象是有限正分次生成空间上的 connected cochain
associative tensor DG algebra

\[
A=(T(V),d),\qquad V=\bigoplus_{n>0}V^n,\qquad |d|=1,
\]

态射保持单位、内部次数和 differential；coproduct 是在 \(k\) 上 amalgamated
的 free product。全文只讨论严格 DG 同构，不讨论 quasi-isomorphism。

本包给出两个纸笔定理。

1. **任意 profile 的可线性化定理。** 所有“存在纯线性 presentation”的严格
   DG 同构类构成一个自由交换 coproduct 子幺半群，因此具有 cancellation。
2. **分离权重定理。** 对满足一个显式加法分离条件的固定 weight support，所有
   differential、所有分次代数态射和所有可能的 coproduct 因子都自动落在纯线性
   情形；所以得到不附加 differential 假设的、相对于整个 weighted 范畴的
   Krull--Schmidt 与 cancellation。特别地，对每个 \(m\ge2\)，生成元全部位于
   \([m,2m-2]\) 的对象构成这样的无限族。

这些结论的证明不依赖有限枚举。随附的两套 \(\mathbf F_2\) 程序只作有限回归证书。

## 1. 定义与记号

令 \(A_+=\ker(A\to k)\)，并记 indecomposable quotient

\[
Q(A)=A_+/(A_+)^2.
\]

对 \(A=T(V)\)，自然地 \(Q(A)\cong V\)。微分保持 \(A_+\) 和 \((A_+)^2\)，
所以在 \(Q(A)\) 上诱导次数 \(+1\) 的线性微分 \(d_Q\)。

### 定义 1.1：纯线性与可线性化

- presentation \((T(V),d)\) 称为**纯线性**，若 \(d(V)\subseteq V\)；此时
  \(C=(V,d|_V)\) 是有限维正分次 cochain complex。
- 一个严格 DG 同构类称为**可线性化**，若它至少有一个纯线性 presentation。
  这一定义按同构类给出，不要求每个自由生成子空间都表现为纯线性。

对有限维正分次复形 \(C\)，以 \(\mathbb T(C)\) 表示在 \(T(C)\) 上把复形微分
唯一延拓为 graded derivation 所得的 tensor DG algebra。

### 定义 1.2：分离 weight support

设 \(S\subset\mathbf Z_{>0}\) 为有限集合，并令

\[
\Sigma_{\ge2}(S)
=\{s_1+\cdots+s_r:r\ge2,\ s_i\in S\}.
\]

称 \(S\) **线性分离**，若

\[
\boxed{
\bigl(S\cup(S+1)\bigr)\cap\Sigma_{\ge2}(S)=\varnothing,
}
\qquad S+1=\{s+1:s\in S\}.
\]

这个条件同时排除两类高词长项：生成元本身权重处的 nonlinear triangular
correction，以及 differential 目标权重处的 nonlinear Taylor term。

### 定义 1.3：复形原子

记

- \(S_n\)：只在次数 \(n\) 有一个 \(k\)，微分为零的 sphere complex；
- \(D_n\)：只在次数 \(n,n+1\) 各有一个 \(k\)，且
  \(d:k^n\xrightarrow{1}k^{n+1}\) 的 disk/contractible complex。

## 2. \(Q\) 控制纯线性对象的严格同构类

### 引理 2.1

任意严格 DG algebra 同构

\[
F:\mathbb T(C)\longrightarrow\mathbb T(C')
\]

在 indecomposable quotient 上诱导复形同构

\[
Q(F):C\xrightarrow{\sim}C'.
\]

反过来，任意复形同构 \(f:C\to C'\) 唯一延拓为严格 DG algebra 同构

\[
T(f):\mathbb T(C)\xrightarrow{\sim}\mathbb T(C').
\]

#### 证明

\(F\) 保持增广理想及其平方，因此诱导可逆的分次线性映射 \(Q(F)\)。因为
\(F d=dF\)，在 quotient 上仍有 \(Q(F)d_Q=d_QQ(F)\)，故它是复形同构。

反向由 tensor algebra 的 universal property，\(f\) 唯一延拓为代数同构
\(T(f)\)。两边与微分的交换在生成元上成立；两边都是与乘法相容的 graded
derivation identity，故在所有 tensor words 上成立。∎

### 定理 2.2：可线性化同构类幺半群

有限维正分次复形的同构类在直和下形成的交换幺半群，与可线性化 weighted
tensor DG algebra 严格同构类在 coproduct 下形成的子幺半群自然同构：

\[
\boxed{
[C]\longmapsto[\mathbb T(C)].
}
\]

#### 证明

满射是“可线性化”的定义。单射由引理 2.1：若
\(\mathbb T(C)\cong\mathbb T(C')\)，则 \(C\cong C'\)。另一方面，tensor
algebra 的 coproduct universal property 给出

\[
\mathbb T(C)*_k\mathbb T(E)\cong\mathbb T(C\oplus E),
\]

其中 differential 是两块的直和。因此该双射保持幺元和运算。∎

### 非线性三角同构不会破坏定理，但会破坏“范畴等价”

一般 profile 中，一个纯线性对象仍可能有 nonlinear DG automorphism。例如

\[
|x|=1,\quad |z|=2,\quad dx=dz=0,
\qquad x\mapsto x,\quad z\mapsto z+x^2
\]

就是诱导 \(Q\) 上恒等映射的非线性自同构。因此定理 2.2 只断言**同构类幺半群**
的同构；不把全部 DG morphism 范畴误写成复形范畴。

关键点是：额外三角项也许增加同一对象的 automorphisms，却不可能把两个
非同构的 \(Q\)-complex 变成同构；引理 2.1 已给出必要条件，而线性延拓给出充分
条件。

## 3. 纯线性子幺半群的自由性与 cancellation

### 命题 3.1：有限维复形的显式 Krull--Schmidt

对有限维正分次复形 \(C\)，令

\[
r_n=\operatorname{rank}(d:C^n\to C^{n+1}),
\qquad h_n=\dim_kH^n(C).
\]

则存在复形同构

\[
\boxed{
C\cong
\bigoplus_{n>0}S_n^{\oplus h_n}
\oplus
\bigoplus_{n>0}D_n^{\oplus r_n}.
}
\]

该原子多重集唯一。

#### 证明

在每个次数取

\[
B^n=\operatorname{im}d^{n-1}\subseteq
Z^n=\ker d^n\subseteq C^n,
\]

并选择向量空间分解

\[
C^n=B^n\oplus H^n\oplus L^n,
\]

其中 \(H^n\) 是 \(B^n\) 在 \(Z^n\) 中的补空间，\(L^n\) 是 \(Z^n\) 在
\(C^n\) 中的补空间。限制

\[
d:L^n\xrightarrow{\sim}B^{n+1}
\]

是同构：它由 \(L^n\cap\ker d=0\) 得到单射，由 \(B^{n+1}=\operatorname{im}d^n\)
得到满射。分别选择 \(H^n\) 的基和经此同构配对的 \(L^n,B^{n+1}\) 的基，就得到
所示 sphere/disk 分解。多重数 \(h_n,r_n\) 是复形同构不变量，所以唯一。∎

### 定理 3.2：任意 profile 的纯线性 cancellation

可线性化严格 DG 同构类的 coproduct 子幺半群，是以下原子同构类上的自由交换
幺半群：

\[
\mathbb T(S_n)\quad(n>0),
\qquad
\mathbb T(D_n)\quad(n>0).
\]

特别地，若 \(A,B,C\) 都可线性化，则

\[
\boxed{
A*_kC\cong B*_kC\Longrightarrow A\cong B.
}
\]

#### 证明

由定理 2.2 把 coproduct 等式搬到有限维复形的直和等式，再由命题 3.1 比较
所有 \(h_n,r_n\) 的多重数即可。∎

这里的量词只覆盖三个 operand 都属于可线性化子幺半群的 cancellation。定理
3.2 本身不声称可线性化对象的任意 ambient coproduct 因子也必可线性化；后者在
下一节的 support 分离条件下成立。

## 4. 分离 support 上的全对象 Krull--Schmidt

固定线性分离的有限 \(S\subset\mathbf Z_{>0}\)，考虑所有 generator profile
support 包含于 \(S\) 的 tensor DG algebras。

### 引理 4.1：所有 differential 和 morphism 自动线性

若 \(V\) 的 support 包含于 \(S\)，则对每个 \(n\in S\)，

\[
T(V)^n=V^n,
\qquad
T(V)^{n+1}=V^{n+1}.
\]

因此每个 degree-\(+1\) differential 都满足 \(d(V)\subseteq V\)，每个保持次数
的 unital algebra map \(T(V)\to T(W)\) 在生成元上的像也都位于 \(W\)。

#### 证明

任意长度至少二的 tensor word 的权重属于 \(\Sigma_{\ge2}(S)\)。线性分离条件
说明它不能等于 \(n\) 或 \(n+1\)；所以显示的两个次数中没有 decomposable word。
代数 map 与 differential 的次数约束于是分别给出两条结论。∎

### 定理 4.2：分离 weight support 的 ambient Krull--Schmidt 与 cancellation

对固定线性分离 \(S\)：

1. support 包含于 \(S\) 的 tensor DG algebra 范畴，与 support 包含于 \(S\) 的
   有限维 cochain complex 范畴等价；
2. coproduct 对应复形直和；
3. 每个对象在**整个 weighted tensor DG 范畴中**的不可分解 coproduct 因子
   多重集唯一；其因子恰是
   
   \[
   \mathbb T(S_n)\ (n\in S),
   \qquad
   \mathbb T(D_n)\ (n,n+1\in S);
   \]
4. 对 support 都包含于 \(S\) 的 \(A,B,C\)，有
   
   \[
   A*_kC\cong B*_kC\Longrightarrow A\cong B.
   \]

#### 证明

引理 4.1 说明对象自动是复形的 tensor 延拓，且所有态射都唯一来自生成元上的
链映射；这给出第 1 条。coproduct 的显式模型给出第 2 条，命题 3.1于是给出该
子范畴内的自由交换分解与 cancellation。

还需检查第 3 条中“整个 weighted 范畴”的量词。若

\[
A\cong B*_kC
\]

且 \(A\) 的 profile support 包含于 \(S\)，profile 的可加性迫使 \(B,C\) 的
profile support 也都包含于 \(S\)。引理 4.1 随即迫使 \(B,C\) 也自动线性。
所以 ambient 中不存在逃出该子范畴的额外分解，命题 3.1 的唯一性就是 ambient
唯一性。∎

### 推论 4.3：一个显式的新无限族

对任意整数 \(m\ge2\)，令

\[
I_m=\{m,m+1,\ldots,2m-2\}.
\]

则 profile support 包含于 \(I_m\) 的全部 weighted tensor DG algebras 具有
定理 4.2 的 ambient Krull--Schmidt 与 cancellation。

#### 证明

长度至少二的词权重至少为 \(2m\)，而

\[
I_m\cup(I_m+1)\subseteq[m,2m-1].
\]

两者不交，所以 \(I_m\) 线性分离。∎

这是任意域上的无限族；每个 \(m\ge3\) 都允许多个相邻生成次数和非零线性
微分，不只是零 differential 的单权重退化情形。

## 5. 边界与 sharpness

区间上界 \(2m-2\) 对“所有对象自动线性”这个论证是 sharp 的。把上界增到
\(2m-1\) 后，取

\[
|x|=m,\qquad |z|=2m-1,\qquad dx=0,\qquad dz=x^2.
\]

则 \(d^2=0\)，但 differential 不是纯线性。它也不可线性化：它在 \(Q(A)\) 上的
诱导 differential 为零，所以由引理 2.1，任何与它同构的纯线性 presentation
也只能具有零 differential。若它严格 DG 同构于零 differential，对任意假定同构
\(F\) 都有 \(F d=d'F=0\)，由 \(F\) 的单射性推出 \(d=0\)，矛盾。

这个例子只说明线性归约在首个边界权重就失效；它**不是** cancellation 反例，
也不表示线性分离条件是 cancellation 的必要条件。

## 6. 双实现有限回归证书

计算窗口严格固定为：

- 域：\(\mathbf F_2\)；
- weights：\(\{4,5,6\}\)；
- 每个次数的生成元维数：\(0,1,2\)；
- 共 \(3^3=27\) 个 profiles；
- 每个 profile 穷尽全部矩阵对 \(d_4,d_5\)，保留且仅保留
  \(d_5d_4=0\)；
- 使用完整 \(\prod_i GL(V^i)\) 作用求轨道；
- 穷尽所有公共因子非零、且总维数仍逐次数不超过 2 的稳定化映射。

两套实现得到同一个 canonical mathematical payload hash：

`e84efb5fffc2eb8f59257649d65741bfbe0857b4153042556d3227f358b29334`。

精确总数为：

| 项目 | 数值 |
|---|---:|
| raw matrix-pair candidates | 499 |
| square-zero complexes | 207 |
| complete base-change orbits | 61 |
| stabilization maps | 318 |
| source-class evaluations | 443 |
| cancellation collisions | 0 |

主实现使用 bit-packed column matrices；独立实现不 import 主实现，使用不可变
row-major matrices、逐坐标矩阵乘法与 RREF。该窗口只是对纸笔定理的回归检查，
绝不从 0 个 collision 外推一般结论。

## 7. 逻辑边界

- 所有结论都是 strict DG-isomorphism 结论，不是 quasi-isomorphism 结论。
- 定理 3.2 的 cancellation 只在“可线性化类”子幺半群内取三个 operand。
- 定理 4.2 才给出对固定线性分离 support 的全对象、ambient factorization 结论。
- 线性分离条件是充分条件，不声称必要。
- 边界 differential \(dz=x^2\) 不是 cancellation 反例。
- 有限 \(\mathbf F_2\) 验证不参与任意域证明，也不扩大定理的量词。

## 8. Replay

```powershell
python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.weighted_linearizable_cancellation\CodexAIGC.verify_linearizable_primary.py" --check-only
python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.weighted_linearizable_cancellation\CodexAIGC.verify_linearizable_independent.py" --check-only
```

两条命令均应打印 `PASS`、总数 `499 / 207 / 61`、cancellation 数字
`318 / 443 / 0` 以及上述共同 payload hash。文件级 SHA256、精确 scope 与逻辑
边界见同目录 `CodexAIGC.manifest.json`。
