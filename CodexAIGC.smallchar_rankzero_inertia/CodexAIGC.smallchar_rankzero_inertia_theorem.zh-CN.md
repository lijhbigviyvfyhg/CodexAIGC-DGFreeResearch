# 小特征 rank-zero 边界的稳定子群概形与 full DG inertia

## 0. P1 修订、完整结论与边界

本文件研究 profile \((1,1,2)\) minimal zero-product、
rank\((W)=0\) 层的稳定子群概形。设 \(V\) 是二维 \(k\)-向量空间，并记

\[
X=\Gamma^3(V)=(V^{\otimes3})^{S_3},\qquad
T_2=V^{\otimes2}\simeq\mathbb G_a^4,
\]

\[
H=\operatorname{GL}(V),\qquad
G_0=\operatorname{GL}(V)\times\mathbb G_m.
\]

### P1 更正声明

R047 的旧版本把 \(G_0\) 误称为完整 DG 自同构群，并据此把 quotient stack
误写成 direct product。完整的分次自由代数自同构还允许 degree-two generator
加任意 quadratic word；这些 translations 组成 \(T_2\)。正确的完整群是

\[
\boxed{\widetilde G=T_2\rtimes G_0,}
\]

其中采用线性换元
\(v\mapsto Pv,\ z\mapsto s^{-1}z\) 的约定时，\(G_0\) 对 translations 的
共轭作用为

\[
\boxed{(P,s)\cdot h=sP^{\otimes2}h.}
\]

本修订保留旧文件中已经正确的 twisted-\(H\) 稳定子表、特征二代数自同构群
概形和特征三闭方程。尤其 \(r_\kappa\) 的矩阵左下角原本就是 \(+z\)，本次
没有把它改成上三角或改号。

这里完成三件事。

1. 区分 effective twisted group \(H\)、translation-rigidified linear group
   \(G_0\) 与 full DG group \(\widetilde G\)，并写出两个核及其作用。
2. 在特征 \(2\)，完整分类六类三维交换含幺代数的
   \(\operatorname{Stab}_H\) 群概形；在特征 \(3\)，对既有 strict normal
   forms 逐一给出 \(\operatorname{Stab}_H\) 的稳定子闭方程、Lie 代数、
   几何约化部分与非约化性。
3. 从每个 \(\operatorname{Stab}_H\) 精确恢复 \(G_0\)-inertia 与 full DG
   inertia，并记录 \(\mathbb G_a^4\) 对 good/adequate moduli 的阻碍。

**COMPLETE：** 群层级、特征 \(2\) 六类 \(H\)-inertia、特征 \(3\) 每个
strict normal form 的方程级 \(H\)-稳定子，以及由它们恢复的 full DG
inertia 都是完整结论。

**OPEN：** 对 imperfect characteristic \(3\) 非有理分支，本文不进一步
分类这些秩 \(6\) 非约化 \(H\)-稳定子随 \((B,C,t)\) 的所有 \(k\)-下降同构
类型；也不构造 effective stack \([X/H]\) 的 coarse moduli space。本文绝不
把 \(k\)-点稳定子当作群概形稳定子。

## 1. 三层群：\(H\)、\(G_0\) 与 \(\widetilde G\)

在 \(X\) 上定义

\[
h\star T=\det(h)^{-1}h^{\otimes3}T\qquad(h\in H).
\]

translation-rigidified 线性群的作用是

\[
(P,s)\cdot T=sP^{\otimes3}T.
\]

quadratic translations \(T_2\) 在 zero-product 层上平凡作用：因为
\(dV=0\)，换元 \(z\mapsto z+h\) 满足 \(d(z+h)=dz\)。因此
\(\widetilde G\)、\(G_0\) 与 \(H\) 给出相同 strict orbit set，但它们的
inertia 与 quotient stacks 不同。

定义群概形同态

\[
\Phi_0:G_0\longrightarrow H,\qquad
\Phi_0(P,s)=s\det(P)P.
\]

### 定理 1.1（线性刚化层的中心分裂）

在任意基底概形上都有分裂中心正合序列

\[
1\longrightarrow K\longrightarrow G_0
\overset{\Phi_0}{\longrightarrow}H\longrightarrow1,
\]

其中

\[
K=\{(tI_2,t^{-3}):t\in\mathbb G_m\}\simeq\mathbb G_m,
\]

而分裂为

\[
\sigma:H\longrightarrow G_0,\qquad
M\longmapsto(M,\det(M)^{-1}).
\]

此外

\[
\det(\Phi_0(P,s))^{-1}\Phi_0(P,s)^{\otimes3}
=sP^{\otimes3}.
\]

所以 \(G_0\simeq K\times H\)，且对每个 \(T\in X(k)\)，作为群概形有

\[
\boxed{
\underline{\operatorname{Stab}}_{G_0}(T)
\simeq K\times
\underline{\operatorname{Stab}}_H(T).}
\]

这一 direct-product 公式只属于 \(G_0\)，不能替代 full DG group。

#### 证明

若 \(M=s\det(P)P\)，则

\[
\det(M)=s^2\det(P)^3,
\qquad
\det(M)^{-1}M^{\otimes3}=sP^{\otimes3}.
\]

分裂公式直接证明 \(\Phi_0\) 忠实平坦满射。若
\(\Phi_0(P,s)=I_2\)，则 \(P=tI_2\) 且 \(s=t^{-3}\)，从而核正是
\(K\)。该核在 \(G_0\) 中为中心，所以 \(G_0\simeq K\times H\)。

### 定理 1.2（full semidirect kernel 与 relative gerbe）

令 \(\widetilde\Phi:\widetilde G\to H\) 在 \(T_2\) 上取平凡映射、在
\(G_0\) 上取 \(\Phi_0\)。则有分裂正合序列

\[
\boxed{
1\longrightarrow N\longrightarrow\widetilde G
\overset{\widetilde\Phi}{\longrightarrow}H\longrightarrow1,
\qquad N=T_2\rtimes K.}
\]

这里 \(K\) 不再是 full group 中的中心核。事实上

\[
(tI_2,t^{-3})\cdot h
=t^{-3}(tI_2)^{\otimes2}h=t^{-1}h,
\]

所以 \(K\) 在 \(T_2\) 上具有 weight \(-1\)。特别地，\(N\) 不是
\(T_2\times K\) 的直积群。对每个 \(T\)，完整 DG inertia 为

\[
\boxed{
\underline{\operatorname{Stab}}_{\widetilde G}(T)
=T_2\rtimes
\bigl(K\times\underline{\operatorname{Stab}}_H(T)\bigr).}
\]

由于 \(N\) 在 \(X\) 上平凡作用，映射

\[
\boxed{[X/\widetilde G]\longrightarrow[X/H]}
\]

是 relative \(BN\)-gerbe；更准确地说，其 band 是由 \(H\) 对 \(N\) 的
共轭作用扭出的相对群概形。因为这个作用非平凡，不能把 full stack 写成
\([X/H]\) 与某个固定 classifying stack 的 direct product。

加入在 \(X\) 上平凡作用的 \(T_2\) 后，full kernel 就是
\(T_2\rtimes K\)。上面的 weight \(-1\) 计算证明该核不是中心直积。
稳定子公式是
\(\widetilde\Phi^{-1}(\operatorname{Stab}_H(T))\) 的直接展开；
relative-gerbe 陈述则是平凡作用核的 quotient-stack 标准描述。

### 1.3 full stack 的 good/adequate moduli 阻碍

每个 full DG stabilizer 都含正规子群

\[
T_2\simeq\mathbb G_a^4.
\]

对任意几何点的 full stabilizer \(Q\)，\(T_2\) 是 smooth connected
normal unipotent subgroup，故

\[
0\ne T_2\subset
R_u\!\left(\bigl((Q_{\bar k})_{\mathrm{red}}\bigr)^0\right).
\]

所以其 geometric reduced identity component 不是 reductive；正特征时它
更不可能是 torus。由 linearly-reductive affine group scheme 的分类，
\(Q\) 不是 linearly reductive。因此 full affine stack
\([X/\widetilde G]\) 以及任意非空 full semistable stack 的闭轨道点都具有
非 linearly-reductive inertia；由 good-moduli-space 的闭点稳定子必要条件，
它们在任何特征都不可能具有相应的 good moduli morphism。

全仿射 stack 甚至不是 adequate。零张量给出零截面

\[
B\widetilde G\longrightarrow[X/\widetilde G],
\]

而遗忘张量给出反向投影，二者的复合是
\(\operatorname{id}_{B\widetilde G}\)。所以 \(B\widetilde G\) 是
\([X/\widetilde G]\) 的 retract。若后者到 \(\operatorname{Spec}k\) adequate，
则由 adequate affineness 的 power-lifting 定义，retract
\(B\widetilde G\to\operatorname{Spec}k\) 也 adequate。可是
\(\widetilde G\) 有非零光滑连通正规幺幂子群 \(T_2\)，故不是 reductive，
也不是 geometrically reductive；而 \(BG\to\operatorname{Spec}k\) adequate
等价于 \(G\) geometrically reductive。矛盾。

## 2. 特征二：六类 cubic-algebra inertia 的完整表

本节设 \(\operatorname{char}k=2\)。此时
\(\Gamma^3(V)\simeq\operatorname{Sym}^3(V)\)，twisted \(H\)-轨道对应三维
交换含幺 \(k\)-代数。这个对应在任意 \(k\)-代数 \(R\) 上兼容基变换，故

\[
\underline{\operatorname{Stab}}_H(f)
\simeq\underline{\operatorname{Aut}}_{k\text{-alg}}(R_f)
\]

是群概形同构，而不只是 \(k\)-点双射。

记

\[
\mathcal D_2
=\operatorname{Spec}k[r,s,s^{-1}]/(r^2),
\]

其 \(R\)-点通过 \(\epsilon\mapsto r+s\epsilon\) 作用于
\(R[\epsilon]/(\epsilon^2)\)。它的约化群为 \(\mathbb G_m\)，但
\(\dim_k\operatorname{Lie}\mathcal D_2=2\)，故非光滑。
若群乘法取代数自同构的复合
\(\phi_{r,s}\circ\phi_{r',s'}\)，则

\[
(r,s)\cdot(r',s')=(r'+s'r,ss').
\]

相应 Hopf 结构为

\[
\Delta(r)=r\otimes s+1\otimes r,\qquad
\Delta(s)=s\otimes s,\qquad
\epsilon(r)=0,\quad\epsilon(s)=1,\qquad
S(r)=-s^{-1}r,\quad S(s)=s^{-1}.
\]

### 定理 2.1（特征二六类稳定子群概形）

| DF form | 三维代数 \(A\) | \(\underline{\operatorname{Aut}}(A)\) | 几何约化 / Lie | 光滑性 |
|---|---|---|---|---|
| \(0\) | \(k\oplus\mathfrak m,\ \mathfrak m^2=0,\ \dim\mathfrak m=2\) | \(\operatorname{GL}(\mathfrak m)\simeq\operatorname{GL}_2\) | \(\operatorname{GL}_2\) / 4 | 光滑 |
| \(X^3\) | \(k[t]/(t^3)\) | \(t\mapsto s t+u t^2,\ s\in\mathbb G_m,u\in\mathbb G_a\) | 同自身 / 2 | 光滑 |
| \(X^2Y\) | \(k\times k[\epsilon]/(\epsilon^2)\) | \(\mathcal D_2\) | \(\mathbb G_m\) / 2 | **非光滑、非约化** |
| \(X^2Y+XY^2\) | \(k^3\) | 常值有限 étale 群概形 \(S_3\) | \(S_3\) / 0 | 光滑 |
| \(X^2Y+pXY^2+qY^3\) | \(k\times L\)，\(L/k\) 二次域 | 见下文 | 见下文 | 依可分性 |
| \(X^3+bX^2Y+cXY^2+dY^3\) | 三次域 \(E/k\) | \(S_3\) 的有限 étale \(k\)-form | 6 个几何点 / 0 | 光滑 |

二次域行分成两类。

- 若 \(L/k\) 可分，则它自动是二次 Galois 扩张，
  但这里需要计算的是三维代数 \(A=k\times L\) 的自同构群概形，而不是
  只计算 \(\underline{\operatorname{Aut}}_k(L)\)。准确地说，

  \[
  \underline{\operatorname{Aut}}_{k\text{-alg}}(k\times L)
  \]

  是秩 \(6\) 的有限 étale \(S_3\)-form。其 \(k\)-点确为
  \(\operatorname{Aut}_k(L)\cong C_2\)，但在可分闭包上
  \(k\times L\) 变为 \(\bar k^3\)，从而出现全部六个排列自同构。故
  \(C_2\) 只描述 strict \(k\)-point stabilizer，绝不是完整群概形。
- 若 \(L=k[u]/(u^2+q)\)、\(q\notin k^2\) 纯不可分，则

  对任意 \(k\)-代数 \(R\)，有限 radicial 满射
  \(\operatorname{Spec}(L\otimes_kR)\to\operatorname{Spec}R\) 是 universal
  homeomorphism，因而不产生新的幂等元；同时 \(R\) 与
  \(L\otimes_kR\) 的相对秩分别为 \(1,2\)。所以
  \((k\times L)\otimes_kR\) 的每个 \(R\)-代数自同构都保持两个因子，且
  \(\underline{\operatorname{Aut}}(k\times L)=
  \underline{\operatorname{Aut}}(L)\) 是测试环层面的等式。于是

  \[
  \underline{\operatorname{Aut}}_k(L)(R)
  =\{(r,s)\in R\times R^\times:
  r^2+q(s+1)^2=0\},
  \qquad u\mapsto r+su.
  \]

  其 composition law 与上述 \(\mathcal D_2\) 相同，坐标环的 Hopf 公式
  也相同；方程在该 Hopf 结构下稳定。在恒等点写
  \(s=1+\sigma\)，定义式成为 \(r^2+q\sigma^2\)，没有一次项，故
  \(r,\sigma\) 给出两个独立 Lie 方向。

  标量扩张到含 \(\sqrt q\) 的域后，令
  \(x=r+\sqrt q(s+1)\)，方程成为 \(x^2=0\)。所以其几何约化为
  \(\mathbb G_m\)，Lie 维数为 \(2\)，群概形非光滑且几何非约化。

特征二的不可约三次多项式导数含首项 \(T^2\)，不可能为零，故每个三次域
\(E/k\) 自动可分。上述有限 étale \(S_3\)-form 不必是常值群概形；
若 \(E/k\) 非 Galois，它可只有恒等 \(k\)-点，但在代数闭包上仍有六个
自同构。这再次说明不能从 \(k\)-点个数猜群概形。

#### 证明要点（在任意测试环上）

所有结论都由 \(R\)-点乘法关系推出。

- 对平方零局部代数，写
  \(x\mapsto r+ax+cy,\ y\mapsto s+bx+dy\)。关系
  \(x^2=xy=y^2=0\) 给出
  \(rb+sa=rd+sc=0\)。因 \(ad-bc\) 可逆，必有 \(r=s=0\)，余下恰为
  \(\operatorname{GL}_2(R)\)。
- 对 \(k[t]/(t^3)\)，写 \(t\mapsto r+st+ut^2\)。在特征二，
  \(t'^3=0\) 与 \(s\in R^\times\) 依次强迫 \(r^2=0\) 和 \(r=0\)，故恰有
  \(t\mapsto st+ut^2\)。
- 对 dual numbers，\((r+s\epsilon)^2=r^2\)，所以只得到 \(r^2=0\)，
  而不能把 \(r\) 从非约化测试环中删去。
- \(k^3\)、\(k\times L\)（\(L/k\) 可分二次）与可分三次域都是三维
  finite étale 代数；其自同构群概形都是秩 \(6\) 的 étale
  \(S_3\)-form，但三者的 \(k\)-点群可以分别为 \(S_3,C_2\) 与真子群。

表中第三列始终是 effective
\(\underline{\operatorname{Stab}}_H(T)\)。相应的线性刚化 inertia 与
完整 DG inertia 分别为

\[
\underline{\operatorname{Stab}}_{G_0}(T)
=K\times\underline{\operatorname{Stab}}_H(T),
\]

\[
\underline{\operatorname{Stab}}_{\widetilde G}(T)
=T_2\rtimes
\bigl(K\times\underline{\operatorname{Stab}}_H(T)\bigr).
\]

第二式中的 \(T_2\simeq\mathbb G_a^4\) 不能删掉，也不能把半直积改写成
直积。

## 3. 特征三：所有 strict normal forms 的闭稳定子方程

本节设 \(\operatorname{char}k=3\)。写

\[
T=(A,B,C,D),\qquad
h=\begin{pmatrix}x&y\\z&w\end{pmatrix},\qquad
\delta=xw-yz.
\]

twisted divided-power 作用为

\[
\begin{aligned}
A'&=\delta^{-1}(x^3A+y^3D),\\
B'&=\delta^{-1}x^2zA+xB-yC+\delta^{-1}y^2wD,\\
C'&=\delta^{-1}xz^2A-zB+wC+\delta^{-1}yw^2D,\\
D'&=\delta^{-1}(z^3A+w^3D).
\end{aligned}
\]

### 定理 3.1（函子级稳定子方程）

对任意交换 \(k\)-代数 \(R\)，
\(\underline{\operatorname{Stab}}_H(T)(R)\) 是
\(\operatorname{GL}_2(R)\) 中满足下列四式的矩阵：

\[
\boxed{
\begin{aligned}
F_A&=x^3A+y^3D-\delta A=0,\\
F_B&=x^2zA+\delta(xB-yC-B)+y^2wD=0,\\
F_C&=xz^2A+\delta(-zB+wC-C)+yw^2D=0,\\
F_D&=z^3A+w^3D-\delta D=0.
\end{aligned}}
\]

这些方程连同 \(\delta^{-1}\) 定义闭子群概形。它们对下表的全部 strict
normal forms 均适用，包括 imperfect 域的非有理 \(Q\) 分支。

### 定理 3.2（逐正规形的群概形）

| strict normal form | twisted-\(H\) 稳定子 | Lie 维数 | 几何约化 | 性质 |
|---|---|---:|---|---|
| \(0=(0,0,0,0)\) | \(H=\operatorname{GL}_2\) | 4 | \(\operatorname{GL}_2\) | 光滑 |
| \(m=(0,1,0,0)\) | \(\left\{\left(\begin{smallmatrix}1&y\\0&w\end{smallmatrix}\right):y\in\mathbb G_a,w\in\mathbb G_m\right\}\) | 2 | 同自身 | 光滑 |
| \(r_0=(1,0,0,0)\) | \(\left\{\left(\begin{smallmatrix}x&y\\0&x^2\end{smallmatrix}\right):x\in\mathbb G_m,y\in\mathbb G_a\right\}\) | 2 | 同自身 | 光滑 |
| \(r_1=(1,1,0,0)\) | \(\left\{\left(\begin{smallmatrix}1&y\\0&1\end{smallmatrix}\right):y\in\mathbb G_a\right\}\) | 1 | 同自身 | 光滑 |
| \(r_\kappa=(1,0,\kappa,0),\ \kappa\ne0\) | 下述秩 \(6\) 群概形 \(\mathcal S_\kappa\) | 1 | \(\mu_2\) | **非光滑、非约化** |
| \((1,B,C,t),\ t\notin k^3\) | 代入定理 3.1 的四式 | 1 | 几何上 \(\mu_2\) | 秩 \(6\)，**非光滑、非约化** |

其中 \(\mathcal S_\kappa\) 有精确坐标表示

\[
\boxed{
\mathcal O(\mathcal S_\kappa)
=k[x,x^{-1},z]/
\bigl(z^3,\ z^2-\kappa x^2(x^2-1)\bigr),}
\]

相应矩阵为

\[
\boxed{
\begin{pmatrix}
x & z/(\kappa x)\\
z & 1-z^2/(\kappa x^2)
\end{pmatrix}.}
\]

其行列式为 \(x^3\)。约化后 \(z=0,x^2=1\)，故
\((\mathcal S_\kappa)_{\mathrm{red}}\simeq\mu_2\)。在两个几何点附近，
多项式 \(x^2(x^2-1)\) 对 \(x\) 的导数均非零，因而每个点都有长度 \(3\)
的 \(z^3=0\) 无穷小增厚；总秩为 \(6\)。恒等点的 Lie 方向由 \(z\) 给出，
所以 Lie 维数为 \(1\)。

这里“秩 \(6\)”不是把两条关系误读成相对 \(\mathbb G_m\) 的秩 \(3\)。
事实上两式还蕴含

\[
(x^2-1)z=0,\qquad (x^2-1)^2=0,
\]

因为 \(x,\kappa\) 可逆且 \(z^3=z^4=0\)。令
\(B_0=k[z]/(z^3)\)。模 \(z\) 后，局部化于 \(x\ne0\) 的方程只有两个
单根 \(x=\pm1\)；其导数在两点均可逆。nilpotent Hensel 分解遂给出两个
分别同构于 \(B_0\) 的分支。因此坐标环作为 \(k\)-向量空间恰有维数
\(2\cdot3=6\)，且群概形在 \(k\) 上有限平坦。

#### 证明

前四行直接代入定理 3.1。对 \(r_\kappa\)，四式先给出

\[
\delta=x^3,\qquad z^3=0,
\qquad y=\frac{z}{\kappa x},
\qquad w=1-\frac{z^2}{\kappa x^2}.
\]

再把最后两式代入 \(\delta=xw-yz\)，恰得到

\[
z^2=\kappa x^2(x^2-1).
\]

反向代回四式也全部为零，所以该表示既无遗漏也无赘余。

## 4. characteristic three 的 Lie 条件与非有理分支

令 \(R=k[\varepsilon]/(\varepsilon^2)\)，并写

\[
h=I_2+\varepsilon
\begin{pmatrix}\alpha&\beta\\\gamma&\zeta\end{pmatrix}.
\]

在特征三中所有 entrywise cubes 的一阶变化为零。对
\(T=(1,B,C,D)\)，四个固定条件等价于

\[
\boxed{
\zeta=-\alpha,\qquad
\gamma+\alpha B-\beta C=0,\qquad
-\gamma B-\alpha C+\beta D=0.}
\]

消去 \(\gamma,\zeta\) 后只剩

\[
\boxed{
\alpha(B^2-C)+\beta(D-BC)=0.}
\]

若 \(D=t\notin k^3\)，两系数不可能同时为零；否则
\(C=B^2,t=BC=B^3\in k^3\)。因此非有理分支的 Lie 代数**精确**为一维，
不是仅有维数下界。

取 \(\tau^3=t\)。在 \(k(\tau)\) 上，矩阵

\[
h_0=\begin{pmatrix}1&0\\-\tau&1\end{pmatrix}
\]

把 \(T=(1,B,C,t)\) 送到

\[
(1,B-\tau,\ \kappa,0),
\qquad
\kappa=C+\tau B+\tau^2.
\]

由于 \(\tau\) 对 \(k\) 的次数为三，\(\kappa\ne0\)。继续用约化的
有理-\(Q\) transporter 可把它送入 \(r_\kappa\) 型。因此

\[
\boxed{
(\underline{\operatorname{Stab}}_H(T)_{\bar k})_{\mathrm{red}}
\simeq\mu_2,\qquad
\operatorname{rank}\underline{\operatorname{Stab}}_H(T)=6.}
\]

这里有限平坦性与秩沿忠实平坦扩张 \(k\subset k(\tau)\) fpqc 下降；不是
从 \(k\)-点数推出。

但既有 strict-orbit 定理证明了
\(\underline{\operatorname{Stab}}_H(T)(k)=\{1\}\)。这并不矛盾：在 imperfect
基域上，取 reduced subscheme 与纯不可分基变换不必交换；第二个几何点
无需下降为 \(k\)-点。线性刚化与 full DG 稳定子分别是

\[
K\times\underline{\operatorname{Stab}}_H(T)
\quad\text{与}\quad
T_2\rtimes
\bigl(K\times\underline{\operatorname{Stab}}_H(T)\bigr),
\]

所以即使 twisted-\(H\) 的 \(k\)-点稳定子平凡，full DG inertia 仍含
\(\mathbb G_a^4\rtimes\mathbb G_m\)，从不平凡。

## 5. 可复现证书

主验证器首先检查 \(G_0\to H\) 与 \(\widetilde G\to H\) 两个核、
\(K\) 对 \(T_2\) 的 weight \(-1\)、三层 inertia 公式、relative-gerbe
而非 stack-product 的冻结字段，以及 full affine/semistable moduli 阻碍。
它随后检查符号方程、特征三各 \(\mathbb F_3\)-稳定子 \(k\)-点数、
\(\mathcal S_\kappa\) 参数化及 Lie 方程。独立验证器不导入主验证器，直接在
有限局部环

\[
\mathbb F_p[\varepsilon]/(\varepsilon^2)
\]

上穷举：

- 特征 \(3\) 的全部 \(3888\) 个
  \(\operatorname{GL}_2(\mathbb F_3[\varepsilon]/\varepsilon^2)\) 元素；
- 特征 \(2\) 六张代数表的所有保幺候选基变换。

验证器还真实扩标到 \(\mathbb F_4\)：对应
\(\mathbb F_2\times\mathbb F_4\) 的 form 在 \(\mathbb F_2\) 上稳定子为
\(2\)，扩到 \(\mathbb F_4\) 后代数裂成 \(\mathbb F_4^3\)，稳定子变为
\(6\)。同时 fully split 行保持 \(6\)，cubic-field
\(\mathbb F_8\) 行扩到 \(\mathbb F_4\) 后仍是三次域，稳定子保持 \(3\)。

后一个检查直接看到 dual-number strata 在非约化测试环上出现额外点，
从而不会把 \(k\)-点计数误当作群概形证据。

独立验证器还对 schema v2 的以下字段作 exact frozen assertions：

- `effective_group = H`、`rigidified_linear_group = G0`、
  `full_dg_group = T2 semidirect G0`；
- `kernel = T2 semidirect K` 与 `K_weight_on_T2 = -1`；
- \(G_0\)-inertia 是 direct product，而 full DG inertia 是 semidirect
  product；
- stack 是 relative \(BN\)-gerbe，证书中不存在旧的 `stack_product` 或
  `original_group_inertia` 字段；
- \(r_\kappa\) 矩阵的左下角严格为 `z`。

### 5.1 P1 provenance

修订前五个文件的 SHA-256 为：

| 文件 | 旧 SHA-256 |
|---|---|
| theorem | `41dbae52dd6a7424dad323a512e038d41cb1fe11f3331bbd93e298bceffc3239` |
| primary verifier | `3028d2ade539c3e46c900d2318f391189aca9937b151105ccee7a65fd7b45a76` |
| independent verifier | `ff893b1c6f83d89caa39cc9475827f49c65f4c819af14bedb18ec67c85f99171` |
| certificate | `69eead017359eeb693493e8fb197c65c81215929d962617f88754d131297f445` |
| manifest | `144cb4da9239137d2616fdfaba703f318f7ee50e5f126269d53429f3a9b7ea04` |

主验证器还冻结 UTF-8 解码、replacement character、C0 control、TAB、
TeX delimiter、GFM fence/table 与末尾换行检查。manifest 记录修订后的逐文件
字节数与哈希。

运行：

~~~powershell
python -B .\CodexAIGC.verify_smallchar_rankzero_inertia.py --check-only
python -B .\CodexAIGC.verify_smallchar_rankzero_inertia_independent.py --check-only
~~~
