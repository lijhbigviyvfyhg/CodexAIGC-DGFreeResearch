# \(\mathbf F_2\) 上 profile \((2,2,2,5)\) 的 cubic-tensor 严格轨道 census

## 0. 结论定位

本文给出 profile \((2,2,2,5)\) 的完整 strict orbit census／计数分类：严格同构类的
orbit quotient 恰为

\[
\bigl(\mathbf F_2^3\bigr)^{\otimes 3}/GL_3(\mathbf F_2),
\]

共有 **801,184** 类，其中 **52** 类 coproduct-可分解，**801,132** 类
coproduct-不可分解。完整轨道大小/稳定子 histogram、essential support 分层及
有限 stabilization 窗口均已精确验证。

必须同时说明历史边界：generator support \(S=\{2,5\}\) 满足已有 R045 的
generator-separated 条件

\[
S\cap\Sigma_{\ge 2}(S)=\varnothing.
\]

因此这个 support 的 ambient Krull--Schmidt 与 cancellation 早已由 R045 抽象覆盖。
本文的新贡献是 R054 的 16-bit 数值窗口外首个 27-bit profile 的**完整轨道 census／
计数分类与大型独立回归**，不是一张可查询的 801,184 行代表表，不是首次证明
\(\{2,5\}\)-supported family 的 cancellation，更
没有解决一般 Q002。

| 结果 | 重要性 | 相关性 | 状态 |
|---|---:|---:|---|
| profile 的完整群作用证明与轨道 quotient 描述 | 5/5 | 5/5 | PROVED |
| \(2^{27}\) 张量的完整 strict orbit census | 4/5 | 5/5 | VERIFIED |
| essential support 与本 profile 的 coproduct 判据 | 5/5 | 5/5 | PROVED |
| capped factor census 中的 stabilization 检查 | 3/5 | 4/5 | VERIFIED / R045 REGRESSION |

## 1. 定义与约定

1. **对象。** 工作在 \(\mathbf F_2\) 上的 connected unital associative weighted
   tensor DG algebra
   \(A=(T(Q),d)\)。微分的 cohomological degree 为 \(+1\)，满足 graded
   Leibniz 公式。生成元空间为
   \[
   Q=V\oplus \mathbf F_2z,
   \qquad V=\langle x_0,x_1,x_2\rangle,
   \qquad |x_i|=2,\quad |z|=5.
   \]
2. **严格同构。** strict DG isomorphism 指保单位、保持 weight、保持乘法且与
   \(d\) 交换的代数同构；本文不讨论 quasi-isomorphism。
3. **Coproduct。** 在上述 connected unital DG algebra 范畴中，coproduct 是在
   \(\mathbf F_2\) 上 amalgamated free product。生成元 indecomposable quotient
   取直和，微分取 block sum。
4. **Essential diagonal support。** 对 \(\tau\in V^{\otimes3}\)，令
   \(E_i(\tau)\subset V\) 为第 \(i\) 个 flattening 的像，即固定其余两个位置的
   对偶收缩后所得向量的张成空间。定义
   \[
   E(\tau)=E_1(\tau)+E_2(\tau)+E_3(\tau).
   \]
   它也是满足 \(\tau\in U^{\otimes3}\) 的最小子空间 \(U\subset V\)。称
   \(\dim E(\tau)\) 为 essential support dimension。
5. **原子。** 非单位对象若不能写成两个非单位对象的 coproduct，则称为原子。

## 2. 结构定理：所有微分与完整分次自同构群

### 定理 2.1

每个 profile \((2,2,2,5)\) 的 differential 唯一写成

\[
d(x_0)=d(x_1)=d(x_2)=0,
\qquad
d(z)=\tau\in V^{\otimes3}.
\]

每个 \(\tau\) 都自动满足 \(d^2=0\)。完整 graded algebra automorphism group
恰为 \(GL(V)=GL_3(\mathbf F_2)\)：没有 weight-5 triangular translation，且
\(z\) 的非零 scalar 在 \(\mathbf F_2\) 上只能为 \(1\)。两个 differential
\(d_\tau,d_{\tau'}\) 严格同构，当且仅当存在 \(P\in GL_3(\mathbf F_2)\) 使

\[
\tau'=P^{\otimes3}\tau.
\]

### 证明

weight 3 中没有由 weight 2、5 生成元构成的正长度单词，故
\(d(V)\subset T(Q)_3=0\)。weight 6 中唯一可能的 weight pattern 是
\(2+2+2\)，故 \(d(z)\in V^{\otimes3}\)，而不是某个交换或对称商。

由于 \(d(V)=0\)，对任意 \(\tau\in V^{\otimes3}\) 都有 \(d(\tau)=0\)，所以
\(d^2\) 在全部生成元上为零。二阶 Leibniz 交叉项相消，故 \(d^2\) 本身是 degree
2 derivation；生成元上为零推出整个 tensor algebra 上为零。

再看完整 automorphism，而不只看一个预先刚化的线性子群。对 augmentation ideal
\(A_+\) 取 indecomposable quotient

\[
Q(A)=A_+/A_+^2.
\]

任何 graded algebra automorphism 在 weight 2 indecomposables 上给出
\(P\in GL(V)\)，在一维 weight 5 indecomposables 上给出一个非零 scalar。
weight 2 没有 decomposable correction；而 weight 5 不能写成两个或更多个 2、5
的和，所以 \(T(V)_5=0\)，也没有 \(z\mapsto z+h(X)\) 的 translation。
\(\mathbf F_2^\times=\{1\}\)，故 \(z\) 固定。最后

\[
\phi_Pd_\tau(z)=P^{\otimes3}\tau,
\qquad
d_{\tau'}\phi_P(z)=\tau',
\]

给出所述作用和充要条件。证毕。

> 一般域上还要保留 \(z\mapsto sz\)，作用写成
> \(\tau\mapsto s^{-1}P^{\otimes3}\tau\)。本文的数值结论只属于
> \(\mathbf F_2\)。

### 2.2 关联的三维输入代数变体：two-color minimal \(A_\infty\) datum

这批张量不应包装成普通三维结合代数。令 \(B=V^*\) 并令
\(\mathbf F_2e=(\mathbf F_2z)^*\)。沿用 cobar/\(A_\infty\) 的 cohomological
convention，因本例 \(m=2\)，把

\[
|B|=1-m=-1,
\qquad
|e|=2-3m=-4.
\]

张量 \(\tau\) 通过自然 pairing 给出唯一可能的高运算

\[
m_3:B^{\otimes3}\longrightarrow \mathbf F_2e,
\qquad
m_3(b_1,b_2,b_3)
=\langle b_1\otimes b_2\otimes b_3,\tau\rangle e.
\]

它的 degree 是 \(-1=2-3\)，因为三个输入总 degree 为 \(-3\)，输出 degree 为
\(-4\)。令所有 \(m_1,m_2,m_n\ (n\ne3)\) 为零，并规定含 \(e\)-输入的
\(m_3\) 为零；任何 Stasheff 复合一旦内层输出 \(e\)，外层便为零，所以恒等式
自动成立。

这里也没有隐藏的 nonlinear \(A_\infty\) isomorphism。标准 convention 下
\(F_n\) 的 degree 为 \(1-n\)，故在 \(B^{\otimes n}\) 上输出 degree 为

\[
n(-1)+(1-n)=1-2n.
\]

当 \(n>1\) 时，它既不等于 \(-1\)，也不等于 \(-4\)：后者要求
\(2n=5\)。更一般地，若输入中有 \(a\) 个 \(e\)，则输出 degree 是
\(1-2n-3a\)；方程 \(1-2n-3a=-1\) 或 \(-4\) 在 \(n>1\) 时也无解。
因此 isomorphism 只有 \(F_1\)，orbit quotient 仍由一个 input-space 的 diagonal
\(GL_3\) 与 output-line scalar 作用。

协变/逆变 convention 必须固定。本文 primal convention 是
\(\tau'=s^{-1}P^{\otimes3}\tau\)；对应的三线性型满足

\[
m_{3,\tau'}(b_1,b_2,b_3)
=s^{-1}m_{3,\tau}(P^*b_1,P^*b_2,P^*b_3).
\]

这只是同一 quotient 的 contragredient 描述。它既不是允许三个 tensor leg
独立换基的 \(GL_3^3\)-equivalence，也不是普通结合代数结构常数常见的
\(P\otimes P\otimes P^{-1}\) 作用。

## 3. Burnside 独立轨道数

\(|GL_3(\mathbf F_2)|=168\)。按元素阶分组后，对
\(W=V^{\otimes3}\) 的固定空间维数如下：

| 元素阶 | 元素数 | \(\dim W^g\) | 固定张量数 | 对 fixed-point sum 的贡献 |
|---:|---:|---:|---:|---:|
| 1 | 1 | 27 | \(2^{27}\) | 134,217,728 |
| 2 | 21 | 14 | \(2^{14}\) | 344,064 |
| 3 | 56 | 9 | \(2^9\) | 28,672 |
| 4 | 42 | 7 | \(2^7\) | 5,376 |
| 7 | 48 | 6 | \(2^6\) | 3,072 |

所以

\[
\sum_{g\in GL_3(2)}|W^g|=134{,}598{,}912,
\qquad
\#(W/GL_3(2))=\frac{134{,}598{,}912}{168}=801{,}184.
\]

独立 verifier 直接生成全部 168 个矩阵，计算 \(g^{\otimes3}-I\) 的 binary rank；
它不读取 C# 的群表或变换 lookup。

## 4. 全 \(2^{27}\) 枚举

主实现用两个生成元（矩阵按列编码）

\[
C=(2,4,1),\qquad T=(3,2,4),
\]

并独立闭包验证 \(\langle C,T\rangle=GL_3(2)\) 有 168 元。每个 tensor 用
27-bit `uint` 表示，bit \(i\cdot9+j\cdot3+k\) 是 \(x_ix_jx_k\) 的系数；
visited bitset 占 \(2^{27}\) bits。两个 \(27\times27\) binary 变换各拆成三个
9-bit lookup table，轨道 BFS 不存储 \(2^{27}\) 个 Python object。

完整轨道/稳定子 histogram 为：

| 轨道大小 | 稳定子阶 | 轨道数 | 覆盖张量数 |
|---:|---:|---:|---:|
| 1 | 168 | 2 | 2 |
| 7 | 24 | 4 | 28 |
| 8 | 21 | 2 | 16 |
| 14 | 12 | 2 | 28 |
| 21 | 8 | 26 | 546 |
| 24 | 7 | 20 | 480 |
| 28 | 6 | 26 | 728 |
| 42 | 4 | 146 | 6,132 |
| 56 | 3 | 236 | 13,216 |
| 84 | 2 | 3,862 | 324,408 |
| 168 | 1 | 796,858 | 133,872,144 |
| **总计** |  | **801,184** | **134,217,728** |

枚举按递增最小代表构造逻辑 record
`minimalRepresentative|orbitSize|essentialSupportDimension`；每条 record 只进入
增量 SHA256，哈希后即丢弃。包内没有保存 801,184 行代表表、JSONL 或其他可查询
索引；digest 只绑定该逻辑 record stream，不能充当逐类 normal-form catalogue。
所得 SHA256 为

`0215a7934b9089f96baf6b7d38a9f1a80284a5c1051bc1b852c7238c08ab58f9`。

两个 size-1 轨道中，一个是零张量。另一个是 full-support 原子：其 27-bit code
为 `0x2888a0 = 2656416`，非零 bits 为

\[
[5,7,11,15,19,21].
\]

它是 characteristic 2 中符号全部等于 \(+1\) 的三维 alternating/volume tensor，
且 \(GL_3(2)\) 的 determinant 恒为 1。

## 5. Essential support 与 coproduct

### 引理 5.1（最小 support）

\(E(\tau)\) 是使 \(\tau\in U^{\otimes3}\) 的最小 \(U\subset V\)。

### 证明

若 \(\tau\in U^{\otimes3}\)，任意两个 tensor 位置上的对偶收缩都落在 \(U\)，
故每个 flattening image 都包含于 \(U\)，于是 \(E(\tau)\subset U\)。反过来，
标准 flattening 展开给出
\(\tau\in E_1(\tau)\otimes E_2(\tau)\otimes E_3(\tau)\)，而三个空间都包含于
\(E(\tau)\)，故 \(\tau\in E(\tau)^{\otimes3}\)。证毕。

### 定理 5.2（本 profile 的分解判据）

令 \(A_\tau=(T(V\oplus\mathbf F_2z),d_\tau)\)。则

\[
A_\tau\text{ coproduct-可分解}
\quad\Longleftrightarrow\quad
\dim E(\tau)<3.
\]

更精确地，取 \(V=E(\tau)\oplus C\)，则

\[
A_\tau\cong
\underbrace{(T(E(\tau)\oplus\mathbf F_2z),d_\tau)}_{\operatorname{Core}(\tau)}
*\underbrace{(T(C),0)}_{(3-\dim E(\tau))\text{ 个 degree-2 sphere}}.
\]

core 是原子；因此原子因子多重集由 core 的 strict orbit 和
\(3-\dim E(\tau)\) 唯一确定。

### 证明

正向分解由 \(\tau\in E(\tau)^{\otimes3}\) 直接给出。反向设
\(A_\tau=B*C\) 且两个因子均非单位。Indecomposable quotient 分解为
\(Q(A_\tau)=Q(B)\oplus Q(C)\)。一维 weight-5 生成空间只能属于其中一个因子；
另一个因子只含若干 weight-2 生成元且微分为零。包含 \(z\) 的因子的 weight-2
子空间 \(U\) 必须满足 \(\tau\in U^{\otimes3}\)，故 \(E(\tau)\subset U\)。
另一个因子非平凡使 \(U\ne V\)，所以 \(\dim E(\tau)<3\)。同一论证说明
full-support core 不可继续分解。最后 \(E(P^{\otimes3}\tau)=P E(\tau)\)，所以
core orbit 是 intrinsic invariant，补空间只贡献相应个数的 degree-2 sphere。
证毕。

数值分层如下：

| \(\dim E(\tau)\) | 张量数 | strict 轨道数 | 本 profile 中的性质 |
|---:|---:|---:|---|
| 0 | 1 | 1 | 可分解 |
| 1 | 7 | 1 | 可分解 |
| 2 | 1,764 | 50 | 可分解 |
| 3 | 134,215,956 | 801,132 | 原子 |
| **总计** | **134,217,728** | **801,184** |  |

所以可分解轨道数是 \(1+1+50=52\)，原子轨道数是 801,132。

## 6. 小维 Burnside 与有限 stabilization 窗口

记

\[
P_m=(2^m,5),\qquad S_m=(2^m),\qquad 0\le m\le3.
\]

这里 \(S_m\) 只有零微分一个严格同构类。对
\((\mathbf F_2^m)^{\otimes3}/GL_m(2)\) 做 Burnside 得

\[
(\#P_0,\#P_1,\#P_2,\#P_3)=(1,2,52,801{,}184).
\]

按 full essential support 的 core orbit 数则为

\[
(1,1,50,801{,}132).
\]

原因是每个 tensor 有唯一 essential support，且 support dimension 为 \(r\) 的
\(GL_m\)-orbit 与 full-support \(GL_r\)-orbit 一一对应；若 \(T_m\) 是所有
\(m\)-维 cubic tensor 的轨道数，则 full-support 数为
\(F_0=T_0\)、\(F_m=T_m-T_{m-1}\)。特别地，独立 \(m=2\) Burnside 给出
\(T_2=52\)。

只检查目标仍满足 \(m+c\le3\) 的 degree-2 sphere stabilization

\[
P_m\longrightarrow P_{m+c},\qquad [\tau]\longmapsto[\tau\oplus0].
\]

正的 \((m,c)\) 共有 6 对：

\[
(0,1),(0,2),(0,3),(1,1),(1,2),(2,1).
\]

共有 59 个 source-class evaluations，其中 3 张 map 有多于一个 source class，
共 56 个 multi-source evaluations；collision 为 0。这里 injectivity 不只是有限
哈希碰撞检查：stabilized tensor 的 essential support 和 core orbit 不变，故目标
同构会限制为 core 同构，再由相同的补空间维数恢复原 source orbit。

若公共因子本身含唯一的 weight-5 生成元，则其余 operands 只能是零微分的
\(S_m\)，同一 profile 中每个 \(S_m\) 只有一类，也不可能产生 collision。

量词必须谨慎：\(m\le3\) 的 capped census 对“取已显示对象的因子”封闭，但它不是
coproduct-closed，因为两个 \(P_m\) 的 coproduct 有两个 degree-5 generators。
本文只断言上述 targets 内的 factorization 与 stabilization；完整
\(\{2,5\}\)-supported submonoid 的 ambient cancellation 来源是 R045。

## 7. 两条互相独立的验证链

### 7.1 主实现

`CodexAIGC.enumerate_f2_2225.cs`：

- 枚举全部 \(GL_3(2)\) 矩阵并验证群阶与两个生成元闭包；
- 独立计算元素阶、\(g^{\otimes3}-I\) rank 与 Burnside；
- bitset+BFS 遍历全部 \(2^{27}\) 张量；
- 输出完整 orbit-size/stabilizer/support histograms 与 record digest，但不保存可查询
  代表表；
- `--check-only` 重新全扫并把 fresh mathematical payload 与 certificate 比较。

本机没有 .NET SDK，但有 .NET Framework 4.8 C# compiler，因此构建命令为：

```powershell
& 'C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe' /nologo /optimize+ /platform:x64 /r:System.Web.Extensions.dll /out:CodexAIGC.f2_2225_tensor_orbits.exe CodexAIGC.enumerate_f2_2225.cs
```

### 7.2 不导入主实现的独立 verifier

`CodexAIGC.verify_f2_2225_independent.py` 不 import、不调用、也不逐行翻译 C#：

1. 重新生成 \(GL_m(2)\)，\(0\le m\le3\)，完成小维与三维 Burnside；
2. 生成 \(GL_3(2)\) 的全部 **179** 个子群，并以 `len(subgroups)==179` 作硬断言；
3. 对每个子群 \(H\) 计算 \(\dim(W^H)\)，在子群偏序上作精确 Möbius 型递减：
   \[
   e(H)=2^{\dim W^H}-\sum_{K\supsetneq H}e(K),
   \]
   从而不扫描 \(2^{27}\) 状态就独立恢复完整 stabilizer/orbit-size histogram；
4. 独立扫 \(GL_2(2)\) 的 256 个 tensor，恢复 support-2 的交叉 histogram，再由
   总 histogram 相减得到 support-3 明细；
5. 核对 invariant tensor、support state counts、factor counts、stabilization
   量词及 manifest hashes。

## 8. 精确边界

- 域固定为 \(\mathbf F_2\)；没有外推到其他域。
- 计数分类按 strict degree-preserving DG isomorphism，不是 quasi-isomorphism；这里的
  “完整”指全部轨道的 census、histogram 与 quotient 计数，不指保存了逐轨道代表表。
- 只处理一个 weight-5 generator 与三个 weight-2 generators。
- 完整 automorphism group 在本 profile 中确实是 \(GL_3(2)\)，这是由 weight
  obstruction 证明的结论，不是忽略 triangular translations 的假设。
- 全 \(2^{27}\) 枚举是完整有限定理，但不推出一般 weighted isoclass monoid 的
  Krull--Schmidt 或 cancellation。
- 本结果与 R045 相容并作大规模回归；一般 Q002 仍需研究 R045/R048/R049 之外的
  supports/profiles。

## 9. Replay

在本目录运行：

```powershell
.\CodexAIGC.f2_2225_tensor_orbits.exe --check-only --output CodexAIGC.f2_2225_tensor_orbits_certificate.json
python -B CodexAIGC.verify_f2_2225_independent.py --check-only
```

冻结要求为两条命令连续两轮全部 PASS。
