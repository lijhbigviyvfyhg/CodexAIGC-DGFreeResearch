# 权重 `(1,1,r)` 的统一 minimal 分类

## 1. 约定与范围

设 `k` 为任意域，`r>=2`，

\[
A=T(U\oplus kz),\qquad \dim_kU=2,
\qquad |U|=1,\quad |z|=r.
\]

微分是次数 \(+1\) 的 graded derivation，同构是保持单位和次数的严格
DG-代数同构。本文先处理 minimal 层，即微分诱导的
\[
d_Q:Q(A)=A_+/(A_+)^2\longrightarrow Q(A)
\]
为零。这里 \(Q(A)\) 只在次数 \(1,r\) 非零。若 \(r\geq3\)，则
\(Q(A)^2=Q(A)^{r+1}=0\)，故次数 \(+1\) 的 \(d_Q\) 必为零；所以该
profile 的每个微分都自动 minimal。若 \(r=2\)，唯一可能的线性部分是
\(Q(A)^1\to Q(A)^2=kz\)，其非零 rank-one 层在单独的 \((1,1,2)\)
包中处理。

令 `B=U^vee`。本文中的 character 指非幺结合代数同态 `B -> k`，不要求
保单位。

## 2. 正规参数与平方零方程

次数限制给出唯一分解

\[
d(u)=q(u)\in U^{\otimes2},
\]

以及

\[
d(z)=\tau+a z+(-1)^{r+1}z c,
\]

其中

\[
q:U\to U^{\otimes2},\qquad
a,c\in U,\qquad
\tau\in U^{\otimes(r+1)}.
\]

这里把原始右端系数写成 \((-1)^{r+1}c\)，是为了使 \(a,c\) 同时满足
相同的 group-like 方程。逐词使用 graded Leibniz rule 得到完整恒等式
\[
\boxed{
d^2z=(q(a)-a^{\otimes2})z
+z(c^{\otimes2}-q(c))-\delta\tau .
}
\]
其中 \(\delta=\delta_{r+1}\) 是下面固定的非幺 Hochschild differential。
因此：

1. `d^2|_U=0` 当且仅当 `q` 共结合；
2. \(z\) 在最右端的系数给出 \(q(a)=a^{\otimes2}\)；
3. \(z\) 在最左端的系数给出 \(q(c)=c^{\otimes2}\)；
4. 纯 \(U\) 部分恰为 \(-\delta\tau\)。

因此 `q^vee` 是 `B` 上的结合非幺乘法，`a,c` 分别对偶为有序 characters
`chi_L,chi_R:B -> k`，而 `tau` 是次数 `r+1` 的非幺 Hochschild cocycle：

\[
\tau\in Z^{r+1}_{\mathrm{nu}}
\bigl(B,{}_{\chi_L}k_{\chi_R}\bigr).
\]

这里使用实际 bar cochain 复形

\[
C^n_{\mathrm{nu}}(B,M)=\operatorname{Hom}_k(B^{\otimes n},M),
\]

其 differential 包含左 character 端点、\(n\) 个相邻乘法项和右 character
端点。它等价于外部幺化 \(B^+=k\oplus B\) 的 normalized Hochschild
复形；不使用未注明幺化方式的 `Ext_{B^e}` 简写。

## 3. 符号核验

写 `n=r+1`。对 `tau` 中的第 `i` 个一次字母求微分产生符号
`(-1)^(i-1)`。另一方面，标准 Hochschild differential 为

\[
\begin{aligned}
(\delta f)(b_1,\ldots,b_{n+1})={}&
\chi_L(b_1)f(b_2,\ldots,b_{n+1})\\
&+\sum_{i=1}^{n}(-1)^i
f(b_1,\ldots,b_ib_{i+1},\ldots,b_{n+1})\\
&+(-1)^{n+1}f(b_1,\ldots,b_n)\chi_R(b_{n+1}).
\end{aligned}
\]

故纯 `U` 部分

\[
d(\tau)-a\tau+(-1)^{r+1}\tau c
\]

正好是 `-delta(tau)`。这也说明奇偶号不能直接从 `r=2` 猜测：

- `r` 为偶数时，`d(z)=tau+a z-z c`；
- `r` 为奇数时，`d(z)=tau+a z+z c`。

在特征 2 中两式当然合并。

## 4. 三角自同构与 coboundary

每个保持次数的 graded algebra automorphism 唯一具有形式

\[
u\longmapsto P(u),\qquad
z\longmapsto\gamma z+h,
\]

其中 \(P\in GL(U)\)、\(\gamma\in k^\times\)、
\(h\in U^{\otimes r}\)。次数 \(r\) 的 indecomposable quotient 只有
\(kz\)，而不含 \(z\) 的次数 \(r\) 可分解词恰为 \(U^{\otimes r}\)，
故这已经是完整自同构群。按函数复合，
\[
(P,\gamma,h)(Q,\eta,\ell)
=\bigl(PQ,\gamma\eta,\eta h+P^{\otimes r}\ell\bigr).
\]

固定 \(U,q,a,c\)。先把 \(z'=\gamma z+h\) 解释为同一个微分中的
**被动坐标替换**。由 \(z=\gamma^{-1}(z'-h)\) 逐项代回可得

\[
\tau'=\gamma\tau-\delta h.
\]

这个 \(\tau'\) 是新坐标中的系数。不要把它与主动同构的目标系数混淆：
若
\[
\phi:(A,d_\tau)\longrightarrow(A,d_{\widetilde\tau}),\qquad
\phi|_U=1,\quad \phi(z)=\gamma z+h,
\]
并采用 \(d_{\widetilde\tau}\phi=\phi d_\tau\)，则同一展开等价地给出
\[
\boxed{\widetilde\tau=\gamma^{-1}(\tau+\delta h).}
\]
因此两种写法的缩放方向互逆，但产生相同的 \(k^\times\)-轨道。

一般地，令 \(q'=P^{\otimes2}qP^{-1}\)，并令
\[
\alpha=P^\vee:B_{q'}\longrightarrow B_q,\qquad
\alpha(\xi)=\xi\circ P .
\]
则 \(\alpha\) 是代数同构，主动 DG 同构的参数满足
\[
\chi_L'=\chi_L\circ\alpha,\qquad
\chi_R'=\chi_R\circ\alpha,\qquad
[\tau']=\gamma^{-1}\alpha^*[\tau].
\]
固定一个代数 \(B\) 的代表，令
\(g=\alpha^{-1}\in\operatorname{Aut}(B)\)、
\(\lambda=\gamma^{-1}\)。精确的左作用为
\[
\boxed{
(g,\lambda)\cdot(\chi_L,\chi_R,[\tau])
=\left(
\chi_L\circ g^{-1},\quad
\chi_R\circ g^{-1},\quad
\left[\lambda\,\tau\circ(g^{-1})^{\otimes(r+1)}\right]
\right).
}
\]
所以 \(\operatorname{Aut}(B)\) 会同时搬运 character pair 和其所在的
Hochschild 群；若固定 character pair，只能再除以它在
\(\operatorname{Aut}(B)\) 中的稳定子。\(k^\times\) 与此作用交换，并只
缩放上同调类。

## 5. 分类定理

**定理。** 权重 `(1,1,r)` 的 minimal connected DG tensor algebras 的严格
DG 同构类，与下列数据的同构轨道一一对应：

\[
\boxed{
\left(B,\chi_L,\chi_R,
[\tau]\in HH^{r+1}_{\mathrm{nu}}
(B,{}_{\chi_L}k_{\chi_R})\right),
}
\]

其中 \(B\) 是二维结合非幺 \(k\)-代数，characters 有序。选定每个
\(B\) 的代表后，轨道集精确写成
\[
\boxed{
\coprod_{[B]}
\left[
\coprod_{(\chi_L,\chi_R)\in\operatorname{Char}(B)^2}
HH^{r+1}_{\mathrm{nu}}
(B,{}_{\chi_L}k_{\chi_R})
\right]\Big/
\bigl(\operatorname{Aut}(B)\times k^\times\bigr),
}
\]
作用就是第 4 节的显式公式。当 \(r\geq3\) 时，这已经分类该 profile
的全部微分；当 \(r=2\) 时，它只给出 minimal 层，另加两个 rank-one
正规形才是全分类。

证明的满射来自上面的唯一次数分解；单射来自完整三角自同构正规形。
被动坐标式为 \(\tau'_{\mathrm{coord}}=\gamma\tau-\delta h\)，主动
DG 同构式为
\(\widetilde\tau=\gamma^{-1}(\tau+\delta h)\)；二者都恰好给出上述
上同调类轨道。这里没有把严格同构替换为 quasi-isomorphism。

## 6. 对应的带标记三维 higher-algebra 变体

上述数据还可压缩为一个非常受限的三维 graded \(A_\infty\) 对象。这里
始终采用 **nonunital、uncurved、minimal、cohomological** 约定，即
\(m_0=m_1=0\) 且 \(\deg m_n=2-n\)。为避免 shift 记号的两种相反习惯，
直接规定

\[
\mathcal E^0=B,\qquad
\mathcal E^{1-r}=L=ke,\qquad
\mathcal E^i=0\quad(i\ne0,1-r).
\]

所以 graded dimension 是
\[
\operatorname{gdim}\mathcal E=2t^0+t^{1-r}.
\]
“带标记”只表示保留 graded splitting \(B\oplus L\) 及一维线 \(L\)，
**不**把某个非零向量 \(e\in L\) 固定为结构的一部分；下文选择 \(e\)
只是为了写坐标，允许 \(e\) 作任意非零缩放。

次数本身已经强制运算的全部可能支撑。若 \(m_n\) 的 \(n\) 个输入中有
\(s\) 个来自 \(L\)，则输出在 \(B\) 或 \(L\) 的次数条件分别是
\[
n=2-s(r-1),\qquad n=2-(s-1)(r-1).
\]
对 \(n\geq2\)，仅有 \((n,s)=(2,0),(2,1),(r+1,0)\)。因此除了
\(m_2\) 与 \(m_{r+1}\) 外不可能再有其他运算。仅在 \(r=2\) 时，次数
还容许 \(m_1:L\to B\)，但 minimal 假设 \(m_1=0\) 明确排除了它。

二元乘法 \(m_2\) 在 \(B\) 上就是原结合乘法，并令

\[
b e=\chi_L(b)e,\qquad e b=\chi_R(b)e,\qquad e^2=0.
\]

characters 的乘法性及左右标量作用的交换性恰好保证 \(m_2\) 结合，
即 \(\mathcal E=B\oplus L\) 是带标记的 split square-zero extension。
唯一可能非零的高阶运算为

\[
m_{r+1}:B^{\otimes(r+1)}\longrightarrow ke,
\qquad
m_{r+1}(b_1,\ldots,b_{r+1})
=\tau(b_1,\ldots,b_{r+1})e.
\]

若任一输入在 \(L\) 中则 \(m_{r+1}=0\)。现在固定 Keller 的未悬挂
cohomological 符号：
\[
\sum_{\substack{p+s+t=n\\p,t\geq0,\ s\geq1}}(-1)^{p+st}
m_{p+1+t}
\bigl(1^{\otimes p}\otimes m_s\otimes1^{\otimes t}\bigr)=0,
\]
其中把公式作用到齐次元素时，张量复合按 Koszul rule 取号。arity \(3\)
恒等式就是 \(m_2\) 结合律。
arity \(r+2\) 中含一次 \(m_2\) 与一次 \(m_{r+1}\) 的和，在
\(B^{\otimes(r+2)}\) 上为
\[
\begin{aligned}
&\sum_{p=0}^{r}(-1)^p
m_{r+1}
\bigl(1^{\otimes p}\otimes m_2\otimes1^{\otimes(r-p)}\bigr)\\
&\quad
-m_2(1\otimes m_{r+1})
+(-1)^{r+1}m_2(m_{r+1}\otimes1)
=-\delta\tau .
\end{aligned}
\]
所以 Stasheff 左端精确等于 \(-\delta\tau\)，该恒等式等价于
\(\delta\tau=0\)。两个
\(m_{r+1}\) 的复合只可能出现在 arity \(2r+1\)；内层输出 \(e\)，
外层却只支撑在 \(B^{\otimes(r+1)}\)，故每一项分别为零，而不是靠不同项
相消。其余 Stasheff 恒等式也由 arity 或支撑条件逐项为零。

同样的次数论证也自动限制所有 degree-preserving \(A_\infty\)-morphism；
这不是额外截取的子类。事实上，若 \(F_n\) 的输入中有 \(s\) 个来自
\(L\)，则输出在 \(B'\) 或 \(L'\) 分别要求
\[
n=1-s(r-1),\qquad n=r-s(r-1).
\]
正整数解恰为 \((n,s)=(1,0),(1,1),(r,0)\)。令源对象为
\(\mathcal E=(B,L,m_2,m_{r+1}^{\tau})\)，靶对象为
\(\mathcal E'=(B',L',m_2',m_{r+1}^{\tau'})\)，并选取坐标
\(L=ke,L'=ke'\)。每个 degree-preserving morphism 必且只可能有
\[
F_1|_B=\varphi:B\to B',\qquad F_1(e)=\gamma e',\qquad
F_r(b_1,\ldots,b_r)=h(b_1,\ldots,b_r)e',
\]
其中 \(F_r\) 含 \(L\) 输入时为零，其余 \(F_j=0\)。这是同构当且仅当
\(\varphi\) 是代数同构且 \(\gamma\in k^\times\)；arity \(2\) 还强制
\[
\chi_L'\circ\varphi=\chi_L,\qquad
\chi_R'\circ\varphi=\chi_R.
\]

为完全固定源靶和符号，Keller 的未悬挂 morphism 恒等式写成
\[
\sum_{\substack{a+s+c=n\\a,c\geq0,\ s\geq1}}(-1)^{a+sc}
F_{a+1+c}\bigl(1^{\otimes a}\otimes m_s\otimes1^{\otimes c}\bigr)
=
\sum_{\substack{q\geq1,\ i_j\geq1\\i_1+\cdots+i_q=n}}
(-1)^\theta m_q'
\bigl(F_{i_1}\otimes\cdots\otimes F_{i_q}\bigr),
\qquad
\theta=\sum_{j=1}^{q-1}(q-j)(i_j-1).
\]
在 arity \(r+1\) 把它作用到 \(B^{\otimes(r+1)}\)，逐项移项正好得到
\[
\boxed{
\tau'\circ\varphi^{\otimes(r+1)}
=\gamma\tau-\delta_{\chi_L,\chi_R}h.
}
\]
其余可能出现 \(F_r\) 的 morphism 恒等式中，内层输出都会成为另一个
\(F_r\)、\(m_{r+1}'\) 或 \(m_2'(L',L')\) 的 \(L'\)-输入，故逐项为零；
没有遗漏额外约束。
这里左边明确是**靶** cocycle 拉回到**源** \(B\)，因而不存在缩放方向
歧义。取上同调并固定 \(B=B'\)、\(\varphi=g\in\operatorname{Aut}(B)\)，
得到
\[
[\tau']
=\left[\gamma\,\tau\circ(g^{-1})^{\otimes(r+1)}\right],
\]
characters 同时变为
\((\chi_L\circ g^{-1},\chi_R\circ g^{-1})\)。这正是第 4 节的
\(\operatorname{Aut}(B)\times k^\times\) 作用，其中本段的
\(\gamma\) 等于第 4 节的 \(\lambda\)，也就是 DG 生成元缩放的逆数。
当 \(F_r\ne0\) 时该同构是三角但非 strict；由次数限制，它仍是这里允许
的最一般 \(A_\infty\)-同构。

因此本定理也分类这类三维 nonunital、uncurved、minimal graded
\(A_\infty\) 对象；其运算和同构的支撑均由 grading 自动强制。它不分类
任意三维普通代数，也不分类具有其他 grading 的三维 \(A_\infty\) 代数。
特别地，\(r=2\) 给出 \(m_3\)，而新 profile \(r=3\) 给出 \(m_4\)。

## 7. 有限域规模公式

当 `r>=3` 时，weighted word 维数给出

\[
\dim A_2=4,\qquad
\dim A_{r+1}=2^{r+1}+4,
\]

故所有候选微分的参数维数为

\[
\boxed{M_r=2^{r+1}+12}.
\]

为避免与煤结构 \(q:U\to U^{\otimes2}\) 混淆，把有限域大小记为
\(Q\)。完整分次自同构群在 \(\mathbf F_Q\) 上的阶为

\[
\boxed{
|G_r(\mathbf F_Q)|
=|GL_2(\mathbf F_Q)|(Q-1)Q^{2^r}.
}
\]

对 `r=3`，有

\[
(\dim A_0,\ldots,\dim A_5)=(1,2,4,9,20,44),
\]

因此：

- 参数维数为 28，即原始候选数为 \(Q^{28}\)；
- 自然 `d^2` 系数槽数为 `2 dim A_3+dim A_5=62`；
- 其中符号上可能非零的不同目标词槽为 56；
- `F_2` 的完整三角群阶为 `6*2^8=1536`；
- 结构化有限分类只需二维结合代数、ordered character pairs 与
  `HH^4_nu`，无需遍历全部 `2^28` 候选。

## 8. 机器核验与边界

`CodexAIGC.verify_profile_11r_signs.py` 使用整数系数的非交换自由词引擎，
并用形式 Laurent 符号 \(\gamma,\gamma^{-1}\)（自动约去
\(\gamma\gamma^{-1}\)），
分别构造 literal graded-Leibniz `d^2` 与预期的
coassociativity/group-like/`-delta` 表达式。它对 `2<=r<=8` 逐项验证：

- `d^2u` 的共结合公式；
- `d^2z` 的左右 group-like 方程及 `-delta(tau)`；
- 被动 \(z'=\gamma z+h\) 的
  \(\tau'_{\mathrm{coord}}=\gamma\tau-\delta h\)；
- 主动 \(d_{\mathrm{target}}\phi=\phi d_{\mathrm{source}}\) 的
  \(\tau_{\mathrm{target}}=\gamma^{-1}(\tau+\delta h)\)；
- cohomological \(A_\infty\) 次数、arity \(r+2\) Stasheff
  \(=-\delta\tau\)、\(m_{r+1}\circ m_{r+1}\) 的逐项支撑消失，以及
  Keller morphism 中 \(F_r=h\) 给出
  \(\tau'\circ\varphi^{\otimes(r+1)}=\gamma\tau-\delta h\) 的 coboundary
  符号；
- weighted word、参数、自然槽与实际符号支持计数。

该脚本核验符号恒等式，不替代 universal-property 证明，也不计算有限域轨道。
`F_2,r=3` 的具体 orbit/coproduct 枚举由独立冻结包承担。

**重要性：5/5；与 `(1,1,2)` 的相关性：5/5。** 它把已有 `HH^3`
分类提升成整个 `(1,1,r)` 系列，并给出第一个新 profile `(1,1,3)` 所需的
`HH^4` 精确模型。
