# `rank(W)=0` 边界：binary cubic、三维交换代数与小特征

## 0. 范围、约定与结论等级

本文件只处理 `(1,1,2)` 零乘法块中 \(W_\tau=0\) 的边界。沿用主包的作用约定：

\[
G=\operatorname{GL}(V)\times\mathbb G_m,\qquad
(g,s)\cdot\tau=s\,g^{\otimes3}\tau,\quad \dim V=2.
\]

这里的 `GL_2` 是同一个换基同时作用于三个 tensor slots；绝不是
`GL_2^3`。本文件中的“商”首先指轨道集合或 quotient stack；由于外部
`\mathbb G_m` 会把每个非零轨道退化到零，仿射 GIT 商本身只是一个点。

| 结果 | 重要性 | 与 DG 分类相关度 | 状态 |
|---|---:|---:|---|
| `char(k) != 3` 时 rank-zero 轨道等价于三维交换含幺 `k`-代数同构类 | A | A | 已证明 |
| 代数闭域、`char(k) != 2,3` 的四轨道、稳定子和闭包链 | A | A | 已证明 |
| 任意 `char(k) != 2,3` 的 squarefree 层由 étale cubic algebra 完全分类 | A | A | 已证明 |
| perfect `char(k)=2` 的 orbit/root/étale 分类及任意 char 2 的 cubic-algebra 归约 | A- | A | 已证明；不在此外推 char≠2 的 stabilizer-scheme 光滑性 |
| perfect `char(k)=3` 的 divided-power 完整正规形 | A | A | 已证明；`F_3/F_9` 穷举复核 |
| imperfect `char(k)=3` 的统一显式正规形 | A- | A | **OPEN** |

## 1. rank-zero 空间到底是什么

写

\[
\tau=Ae_{000}
+B(e_{001}+e_{010}+e_{100})
+C(e_{011}+e_{101}+e_{110})
+De_{111}.
\]

由两个收缩列的显式公式，`W_tau=0` 当且仅当同一 weight 的三个
tensor 坐标相等。因此在任意特征都有

\[
\ker W=\Gamma^3(V):=(V^{\otimes3})^{S_3},
\]

即三次 divided symmetric tensors。自然商映射
\(\pi:\Gamma^3(V)\to\operatorname{Sym}^3(V)\) 为

\[
(A,B,C,D)\longmapsto
f_\tau(X,Y)=AX^3+3BX^2Y+3CXY^2+DY^3.
\]

因此：

- 若 `char(k) != 3`，`\pi` 是 `GL(V)`-等变同构，rank-zero 层就是
  ordinary binary cubic forms；
- 若 `char(k)=3`，`\pi` 只保留 `(A,D)`，binary-cubic 根因子分类
  不能直接用于整个 `\Gamma^3(V)`。

这说明本表示真正的坏特征是 3，而不是 2。Cremona 的
`char != 2,3` 假设来自其 Cardano/Hessian 方法，并非本表示分解的最弱假设。

## 2. 本问题的作用：先在 `Gamma^3` 上 twisted，再讨论 binary cubic

在任意特征，先对 divided symmetric tensor \(T\in\Gamma^3(V)\) 定义

\[
M\star_\Gamma T=\det(M)^{-1}M^{\otimes3}T.
\]

定义群同态

\[
\boxed{\Phi:G\to\operatorname{GL}(V),\qquad \Phi(g,s)=s\det(g)\,g.}
\]

若 `M=tg` 且 `t=s det(g)`，则在 `Gamma^3(V)` 上

\[
\det(M)^{-1}M^{\otimes3}=s\,g^{\otimes3}.
\]

所以在**任意特征**，`G` 对 `Gamma^3(V)` 的作用正是
`star_Gamma` 作用沿 `Phi` 的拉回，并且

\[
1\to K\to G\overset{\Phi}{\to}\operatorname{GL}(V)\to1,\qquad
K=\{(tI_2,t^{-3}):t\in\mathbb G_m\},
\]

由 \(M\mapsto(M,\det(M)^{-1})\) 分裂。因此无条件成立的是

\[
\boxed{
\Gamma^3(V)/G\quad\text{与}\quad
\Gamma^3(V)/\operatorname{GL}_2^{\mathrm{tw},\Gamma}
\text{具有同一轨道集合。}}
\]

且

\[
\operatorname{Stab}_G(T)
\simeq K\times
\operatorname{Stab}_{\operatorname{GL}_2^{\mathrm{tw},\Gamma}}(T).
\]

只有当 `char(k) != 3` 时，第 1 节的等变同构
`pi:Gamma^3(V) -> Sym^3(V)` 才把 `star_Gamma` 传到 binary cubic 的
Delone--Faddeev/Cremona twisted action

\[
M\star f=\det(M)^{-1}\operatorname{Sym}^3(M)f.
\]

此时且仅在此处可以写

\[
\boxed{
\Gamma^3(V)/G\quad\text{与}\quad
\operatorname{Sym}^3(V)/\operatorname{GL}_2^{\mathrm{tw}}
\text{具有同一轨道集合，}}
\]

以及

\[
\operatorname{Stab}_G(f)
\simeq K\times\operatorname{Stab}_{\operatorname{GL}_2^{\mathrm{tw}}}(f).
\]

在 `char(k)=3`，`pi` 只见到 `(A,D)`，上述 binary-cubic 商的框式不成立；
必须保留 `Gamma^3(V)` 并使用第 7 节的 divided-power 作用。

这也解释了为什么不能引用只研究 natural/untwisted `GL_2` 且没有额外
总体标量的模空间：那种轨道一般更细。

## 3. Delone--Faddeev 给出的精确代数变体

设 \(f=aX^3+bX^2Y+cXY^2+dY^3\)。在
\(R_f=k1\oplus k\omega\oplus k\theta\) 上定义

\[
\begin{aligned}
\omega\theta&=-ad,\\
\omega^2&=-ac-b\omega+a\theta,\\
\theta^2&=-bd-d\omega+c\theta.
\end{aligned}
\]

这些关系给出交换、结合、含幺的三维 `k`-代数。域上的
Delone--Faddeev 对应给出自然双射

\[
\boxed{
\{\text{binary cubics}\}/\operatorname{GL}_2^{\mathrm{tw}}
\longleftrightarrow
\{\text{三维交换含幺 }k\text{-代数}\}/\simeq .}
\]

并且

\[
\operatorname{disc}(f)=\operatorname{disc}(R_f),\qquad
\operatorname{Stab}_{\operatorname{GL}_2^{\mathrm{tw}}}(f)
\simeq\operatorname{Aut}_{k\text{-alg}}(R_f).
\]

### 定理 3.1（rank-zero 的 cubic-algebra 分类）

设 `char(k) != 3`。则 `(1,1,2)` 零乘法块中 `rank(W_tau)=0`
的 `G(k)`-同构类，与三维交换含幺 `k`-代数的同构类自然一一对应。
若 `R_tau` 为对应代数，则

\[
\boxed{
\operatorname{Stab}_G(\tau)
\simeq\mathbb G_m\times\operatorname{Aut}_{k\text{-alg}}(R_\tau).}
\]

它不是标准层中出现的二维非含幺结合代数，而是 rank-zero 边界自然产生的
三维交换含幺代数。

## 4. 代数闭域、`char(k) != 2,3`：完整四轨道表

设 `k` 代数闭且 `char(k) != 2,3`。非零 cubic 的根重数只有
`3`、`2+1`、`1+1+1` 三种；`PGL_2` 对三个不同点三重传递，故每种
只有一个轨道。记 `N` 为二维向量空间且 `N^2=0`。

| 层 | form 代表 | `R_f` | `Aut(R_f)` | `Stab_G(f)` | 轨道维数 |
|---|---|---|---|---|---:|
| 零 | `0` | \(k\oplus N\), \(N^2=0\) | \(\operatorname{GL}_2\) | \(K\times\operatorname{GL}_2\) | 0 |
| 三重根 | `X^3` | \(k[t]/(t^3)\) | \(t\mapsto\alpha t+\beta t^2\), \(\alpha\ne0\) | \(K\times(\mathbb G_a\rtimes\mathbb G_m)\) | 2 |
| 二重根加单根 | `X^2Y` | \(k\times k[\epsilon]/(\epsilon^2)\) | \(\mathbb G_m\) | \(K\times\mathbb G_m\) | 3 |
| 三个不同根 | `XY(X-Y)` | \(k^3\) | \(S_3\) | \(K\times S_3\) | 4 |

闭包关系是一条严格链：

\[
\boxed{
\{0\}\subset\overline{\mathcal O_{3}}
\subset\overline{\mathcal O_{2+1}}
\subset\overline{\mathcal O_{1+1+1}}
=\operatorname{Sym}^3(V).}
\]

- `\overline{O_3}` 是 twisted cubic 的仿射锥，即所有 `lambda*l^3`；
- `\overline{O_{2+1}}` 是 discriminant `Delta=0` 的不可约超曲面；
- `O_{1+1+1}` 是 `Delta != 0` 的稠密开轨道。

Lőrincz--Raicu--Weyman 在复数域 natural `GL_2` 作用下列出的
`O_0,O_2,O_3,O_4` 正是这四个几何轨道及上述闭包。其 stabilizer
表不能逐字作为本问题的 stabilizer 表；本问题应再乘第 2 节的 `K` 因子。

### GIT 警告

外部尺度给出 `lambda -> 0` 的退化，所以每个非零仿射轨道闭包都含零。
因而 \(k[\operatorname{Sym}^3V]^G=k\)，仿射 categorical quotient
是一点。四个同构类是 orbit/stack 分层，而不是四个闭 GIT 点。

## 5. 任意非代数闭域、`char(k) != 2,3`

### 5.1 squarefree 层的完全不变量

若 `Delta(f) != 0`，则 `R_f` 是三维 étale `k`-代数；反之每个三维
étale `k`-代数都来自 squarefree binary cubic。因此

\[
\boxed{
\{\Delta\ne0\text{ 的 rank-zero 类}\}
\longleftrightarrow
\{\text{étale cubic }k\text{-algebras}\}/\simeq .}
\]

它也可由根除子证明：squarefree `f` 给出 `P^1` 上长度三的 étale
除子 `D_f`；三个几何点间的 Galois-equivariant 双射唯一延拓为
`PGL_2` 变换。

étale cubic algebra 只有以下乘积分解形状，但“形状”通常不是完整不变量：

1. `k^3`：三个 `k`-有理根；
2. `k x K_2`：一个有理根与一个二次不可约因子，`K_2/k` 为二次 étale 扩张；
3. `K_3`：可分三次域扩张，即 irreducible cubic。

第二、第三种仍需记录扩张本身的同构类。只有在有限域上，每个次数的扩张唯一，
故 `F_q`（`char != 2,3`）恰有三个 squarefree 轨道。

### 5.2 singular 层与有限域

`char(k) != 2,3` 时重复根必为 `k`-有理根，因此 singular 层仍只有
\(0,X^3,X^2Y\)，对应第 4 节的三个非 étale cubic algebras。故有限域
`F_q`、`char != 2,3` 的 rank-zero 总轨道数为 6。

| 域 | 六个轨道大小（按代数类型） |
|---|---|
| `F_5` | `1,24,120,80,240,160` |
| `F_7` | `1,48,336,336,1008,672` |

顺序依次为 square-zero、\(k[t]/(t^3)\)、\(k\times k[\epsilon]/(\epsilon^2)\)、
\(k^3\)、\(k\times\mathbb F_{q^2}\)、\(\mathbb F_{q^3}\)。轨道大小严格等于

\[
\frac{|\operatorname{GL}_2(F_q)|}{|\operatorname{Aut}(R_f)|}.
\]

### 5.3 稳定子、Galois 群与 discriminant

对 squarefree `f`，

\[
\operatorname{Stab}_G(f)\simeq
K\times\operatorname{Aut}_{k\text{-alg}}(R_f).
\]

若把三个几何根标为 `S_3`-集合，则

\[
\operatorname{Aut}_{k\text{-alg}}(R_f)
\simeq C_{S_3}(\operatorname{im}\rho_f).
\]

Cremona v4 的 Theorem 18 给出同一四分表：

- irreducible 且 `Delta` 非平方：平凡；
- irreducible 且 `Delta` 为平方：`C_3`；
- 恰一个有理根：`C_2`；
- 完全分裂：`S_3`。

在本作用下

\[
\Delta(s\,g\cdot f)=s^4\det(g)^6\Delta(f),
\]

所以 `Delta` 的平方类是轨道不变量，并等于 étale algebra 的 discriminant
平方类。它只记录 Galois 置换的符号角色，不是完整不变量。

例如在 `Q` 上，`X^3-2Y^3` 与 `X^3-3Y^3` 都不可约，discriminant
分别为 `-108` 与 `-243`，平方类都为 `-3`；但对应三次域判别式不同，
故域不相同，form 也不同轨。因此“因式分解类型 + discriminant 平方类”
在一般域上仍不完备。

### 5.4 Cremona 的 Cardano invariant 应如何使用

Cremona v4 在固定非零 discriminant `Delta` 后，以

\[
L=k[\delta]/(\delta^2+3\Delta),\qquad
z(f)\in(L^\times/L^{\times3})_{N=1}
\]

判定 `SL_2` 与 twisted `GL_2` 等价。它是精确、可计算的
fixed-discriminant 判据；但对全 rank-zero 轨道，Delone--Faddeev 的
cubic algebra 是更直接的完整不变量。

## 6. characteristic 2

因为 `3=1`，第 1 节的 `Gamma^3(V) -> Sym^3(V)` 仍是同构。因此

\[
\boxed{
\operatorname{char}(k)=2
\text{ 时，rank-zero 类仍精确对应三维交换含幺 }k\text{-代数。}}
\]

若 `k` perfect（尤其有限域或代数闭域），第 4--5 节的**轨道、根重数与
étale-algebra 描述**仍成立。这里没有把 `char != 2` 下关于 stabilizer
group scheme 光滑性的隐含性质外推到特征二；本节所需稳定子结论是
`k`-点层面的 `Stab_G(k)=K(k) x Aut_k(R_f)`。`F_2` 穷举同样得到六轨道，大小为
`1,3,6,1,3,2`（代数类型顺序同第 5.2 节）。

若 \(f=aX^3+bX^2Y+cXY^2+dY^3\)，则特征二中

\[
\Delta=(ad+bc)^2.
\]

所以 reduced singular hypersurface 是二次方程 `ad+bc=0`，经典
discriminant 方程给出它的双重 scheme。

若 `k` 非 perfect，cubic-algebra 双射仍是完整结论，但简单的三个
singular normal forms 不再充分。例如

\[
Y(X^2-aY^2),\qquad a\notin k^2,
\]

对应 \(k\times k[\alpha]/(\alpha^2-a)\)，其中二次因子是纯不可分域。
因此任意 char 2 的精确代数归约已完成；imperfect char 2 的逐域参数表
尚未单独展开。

## 7. characteristic 3：divided-power 分类

这一节直接处理 `Gamma^3(V)`。令

\[
h=\begin{pmatrix}a&b\\c&d\end{pmatrix},\qquad\delta=\det h.
\]

用 twisted 作用 `h star T=delta^(-1) h^(tensor 3) T`，完整坐标公式为

\[
\begin{aligned}
A'&=\delta^{-1}(a^3A+b^3D),\\
B'&=\delta^{-1}a^2cA+aB-bC+\delta^{-1}b^2dD,\\
C'&=\delta^{-1}ac^2A-cB+dC+\delta^{-1}bd^2D,\\
D'&=\delta^{-1}(c^3A+d^3D).
\end{aligned}
\]

令 \(M=\{(0,B,C,0)\}\)。则 `M` 是二维子模，并有过滤

\[
0\to M\to\Gamma^3(V)\overset Q\to
V^{(1)}\otimes(\det V)^{-1}\to0,\qquad Q(A,B,C,D)=(A,D).
\]

作用分别为

\[
Q(h\star T)=\delta^{-1}h^{[3]}Q(T),\qquad
(B,C)\mapsto(aB-bC,-cB+dC)\ \text{于 }M.
\]

### 定理 7.1（perfect characteristic 3 正规形）

设 `k` perfect 且 `char(k)=3`。取 `S` 为
\(k^\times/(k^\times)^2\) 的代表集。每个 rank-zero 轨道恰有下列一个代表：

| 层 | `(A,B,C,D)` |
|---|---|
| zero | `(0,0,0,0)` |
| `Q=0, T!=0` | `(0,1,0,0)` |
| `Q!=0, B=C=0` | `(1,0,0,0)` |
| `Q!=0, C=0, B!=0` | `(1,1,0,0)` |
| `Q!=0, C!=0` | `(1,0,c,0)`，`c in S` |

因此

\[
\boxed{\#\text{orbits}=4+|k^\times/(k^\times)^2|.}
\]

- `k` 代数闭时总共 **5** 个轨道（含零）；
- 每个有限域 `F_(3^m)` 有两个平方类，故总共 **6** 个轨道。

#### 证明

`M` 上的矩阵 `(B,C)->(aB-bC,-cB+dC)` 遍历全部可逆二维变换，
故 `Q=0` 的非零向量为一个轨道。

`Q!=0` 时，perfectness 使 Frobenius 满射，从而可规范
`Q(T)=(1,0)`。其 twisted stabilizer 恰为

\[
h=\begin{pmatrix}p&q\\0&p^2\end{pmatrix},\qquad p\ne0.
\]

在 fiber 上

\[
\boxed{
(B,C)\mapsto(pB-qC,p^2C)
=\bigl(p(B-uC),p^2C\bigr),\quad u=q/p.}
\]

故 `C=0,B=0` 单列；`C=0,B!=0` 规范为 `(1,0)`；`C!=0`
先取 `u=B/C` 消去 `B`，余下 `C` 只按平方缩放。唯一性随之成立。

相应 twisted stabilizer 维数依次为 `2,2,1,0`（最后一个有限部分为
`mu_2`）；回到原群 `G` 时各 stabilizer 再乘 `K ~= G_m`。

### 有限模型证书

| 域 | 轨道大小 |
|---|---|
| `F_3` | `1,8,8,16,24,24` |
| `F_9` | `1,80,80,640,2880,2880` |

`F_9` 采用 `F_3[u]/(u^2+1)`，扫描全部 `9^4=6561` 个 tensor；
两个最大轨道正对应 `C` 的 square/nonsquare 两类。

### imperfect characteristic 3 的边界

若 `k` 不 perfect，Frobenius-twisted 作用
\(\delta^{-1}h^{[3]}\) 不一定能把任意非零 `(A,D)` 送到 `(1,0)`；
证明需要的 cube roots 可能不在 `k`。目前：

1. `Q=0` 层仍只有 zero/nonzero 两轨；
2. `Q!=0` 层精确归约为 Frobenius-twisted quotient-line 轨道及其 fiber；
3. 对所有 imperfect char 3 域统一显式的参数表仍为 **OPEN**。

## 8. 经典不变量核对

经典 discriminant 为

\[
\Delta=b^2c^2-4ac^3-4b^3d-27a^2d^2+18abcd.
\]

Cremona v4 还使用 Hessian `H`、cubic covariant `G` 及

\[
4H^3=G^2+27\Delta f^2.
\]

Bhargava--Elkies--Shnidman 以 scaled coordinates `f=[a,3b,3c,d]`
写出 Hessian、Jacobian derivative 与等价 syzygy，并追溯到 Hilbert/Schur。
这里使用这些公式只作来源核对；轨道分类核心是第 2--3 节的群同态与
cubic-algebra 对应。

## 9. 可复现性与开放边界

运行：

```powershell
python .\CodexAIGC.verify_binary_cubic_boundary.py
python .\CodexAIGC.verify_binary_cubic_boundary.py --check-only
```

程序在含特征 3 的有限域上检查 `Gamma^3` 的 `Phi` twisted-tensor
拉回恒等式，并只在 `char != 3` 检查进一步的 binary-cubic 恒等式；
还检查 `F_2,F_5,F_7` 的六个 Delone--Faddeev 轨道、char 3 完整 action 与 fiber 公式；
`F_3` 全部 `81` 个 tensor；以及 `F_9` 全部 `6561` 个 tensor。
有限域结果是回归证书，不代替一般域证明。

当前真实开放项：

1. imperfect characteristic 3 的统一显式正规形；
2. rank-zero cubic-algebra 分层与 DG coproduct/不可分解判据的连接；
3. 与 rank-one 退化层、七个非零二维代数块拼成完整 infinite-field
   `(1,1,2)` 分类。

## 10. 原始文献

- J. E. Cremona, [On the equivalence of binary cubic forms, arXiv:2212.02120v4](https://arxiv.org/abs/2212.02120v4).
- M. Bhargava, A. Shankar, J. Tsimerman, [On the Davenport--Heilbronn theorems and second order terms, arXiv:1005.0672v3](https://arxiv.org/abs/1005.0672v3).
- A. C. Lőrincz, C. Raicu, J. Weyman, [Equivariant D-modules on binary cubic forms, arXiv:1712.09932v1](https://arxiv.org/abs/1712.09932v1).
- M. Bhargava, N. Elkies, A. Shnidman, [The average size of the 3-isogeny Selmer groups of elliptic curves \(y^2=x^3+k\), arXiv:1610.05759v1](https://arxiv.org/abs/1610.05759v1).
- S. Y. Xiao, [On binary cubic and quartic forms, arXiv:1610.09208v2](https://arxiv.org/abs/1610.09208v2).
- R. S. Kulkarni, C. Ure, [A moduli interpretation of untwisted binary cubic forms, arXiv:2103.16691v1](https://arxiv.org/abs/2103.16691v1).
