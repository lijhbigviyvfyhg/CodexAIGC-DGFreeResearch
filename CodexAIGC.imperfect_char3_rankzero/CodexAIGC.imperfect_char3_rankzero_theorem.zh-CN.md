# 任意特征三域上的 rank(W)=0 严格轨道分类

## 0. 结论

设 \(k\) 是任意特征 \(3\) 的域，令

\[
K:=k^3=\{x^3:x\in k\}\subset k,
\qquad H:=\operatorname{GL}_2(k).
\]

在

\[
X=\Gamma^3(k^2)=\{(A,B,C,D):A,B,C,D\in k\}
\]

上采用 twisted 作用

\[
\begin{aligned}
A'&=\delta^{-1}(a^3A+b^3D),\\
B'&=\delta^{-1}a^2cA+aB-bC+\delta^{-1}b^2dD,\\
C'&=\delta^{-1}ac^2A-cB+dC+\delta^{-1}bd^2D,\\
D'&=\delta^{-1}(c^3A+d^3D),
\end{aligned}
\qquad
h=\begin{pmatrix}a&b\\c&d\end{pmatrix},
\quad \delta=ad-bc.
\]

记

\[
\mathcal I_3(k/K)
=\{L:K\subset L\subset k,\ [L:K]=3\}.
\]

这些都是指数一的纯不可分扩张。对每个
\(L\in\mathcal I_3(k/K)\) 任取一次 \(t_L\in L\setminus K\)，并取
\(S\subset k^\times\) 为 \(k^\times/(k^\times)^2\) 的代表集。则每个
严格 \(H(k)\)-轨道恰含下表中的一个代表：

| 层 | 唯一代表 |
|---|---|
| \(Q=(A,D)=0,\ T=0\) | \((0,0,0,0)\) |
| \(Q=0,\ T\ne0\) | \((0,1,0,0)\) |
| \([Q]\in\mathbf P^1(K)\)，零纤维向量 | \((1,0,0,0)\) |
| \([Q]\in\mathbf P^1(K)\)，\(C=0,B\ne0\) | \((1,1,0,0)\) |
| \([Q]\in\mathbf P^1(K)\)，\(C\ne0\) | \((1,0,c,0)\)，\(c\in S\) |
| \([Q]\notin\mathbf P^1(K)\) | \((1,B,C,t_L)\)，\(L\in\mathcal I_3(k/K)\)，\((B,C)\in k^2\) |

换言之，固定每个 \(t_L\) 后，轨道集合得到如下分层双射（分层本身只依赖
\(L\)，但最后一层的坐标参数化依赖所选 \(t_L\)）：

\[
\boxed{
H(k)\backslash X(k)
\simeq
\{0,m,r_0,r_1\}
\sqcup k^\times/(k^\times)^2
\sqcup
\coprod_{L\in\mathcal I_3(k/K)} k^2 .}
\]

最后一个不交并依赖每个嵌入在 \(k\) 内的实际中间域 \(L\)，而不是只依赖
\(L/K\) 的抽象同构类。若 \(k\) perfect，则 \(K=k\)、
\(\mathcal I_3(k/K)=\varnothing\)，公式退化为既有的
\(4+|k^\times/(k^\times)^2|\) 个轨道。

## 1. 术语和结论层次

- **严格轨道**指抽象群 \(H(k)=\operatorname{GL}_2(k)\) 对 \(X(k)\) 的
  轨道集合。
- **精确稳定子**指固定向量本身、而不只是固定其射影直线的稳定子。
- **群概形稳定子**是函子
  \(R\mapsto\{h\in\operatorname{GL}_2(R):h\star T=T\}\)。它包含对非约化
  \(k\)-代数 \(R\) 的无穷小点，不能由 \(k\)-点稳定子恢复。
- \(Q:X\to k^2\) 是 \(Q(A,B,C,D)=(A,D)\)。其射影点写为
  \([Q]=[A:D]\in\mathbf P^1(k)\)。

本定理完整分类的是严格 \(k\)-点轨道。它不声称上述参数集是一个
scheme quotient，也不把 quotient stack 的非有理纤维等同于无稳定子的
仿射平面。

## 2. 从 twisted 作用到 \(\operatorname{PGL}_2(K)\)

先把本文件的 twisted 群与原问题的群连接起来。令

\[
G(k)=\operatorname{GL}_2(k)\times k^\times,
\qquad
(g,\lambda)\cdot T=\lambda g^{\otimes3}T,
\]

并定义群同态

\[
\Phi:G(k)\longrightarrow H(k),
\qquad
\Phi(g,\lambda)=\lambda\det(g)\,g.
\]

它是满射，因为

\[
\Phi\!\left(M,\det(M)^{-1}\right)=M.
\]

若 \(h=\Phi(g,\lambda)\)，直接计算给出

\[
\det(h)^{-1}h^{\otimes3}T
=\lambda g^{\otimes3}T,
\]

所以 twisted \(H(k)\)-作用沿 \(\Phi\) 的拉回恰是原 \(G(k)\)-作用。最后，
\(\Phi(g,\lambda)=I_2\) 迫使 \(g=rI_2\) 且 \(\lambda=r^{-3}\)，故

\[
\ker\Phi
=\{(rI_2,r^{-3}):r\in k^\times\}.
\]

因此两个作用有相同严格轨道集合，且原群稳定子是 twisted 稳定子在
\(\Phi\) 下的原像。

### 引理 2.1（Frobenius 与精确 transporter）

逐项立方给出抽象群双射

\[
F:\operatorname{GL}_2(k)\overset{\sim}{\longrightarrow}
\operatorname{GL}_2(K),
\qquad h\longmapsto h^{[3]}.
\]

对任意非零 \(Q,Q'\in k^2\)，映射

\[
\{h\in H(k):h\star Q=Q'\}
\longrightarrow
\{g\in\operatorname{PGL}_2(K):g\cdot[Q]=[Q']\},
\qquad h\longmapsto[F(h)]
\]

是双射。右侧明确是把 \([Q]\) 送到 \([Q']\) 的全部
\(\operatorname{PGL}_2(K)\) 元素。

#### 证明

在 \(Q\) 上，作用是

\[
h\star Q=\det(h)^{-1}F(h)Q.
\]

若 \(F(h_2)=\lambda F(h_1)\)，其中 \(\lambda\in K^\times\)，则
\(\lambda=r^3\) 有唯一的 \(r\in k^\times\)，且 Frobenius 的单射性给出
\(h_2=rh_1\)。标量矩阵满足

\[
(rI_2)\star Q=rQ.
\]

所以两个 lift 若都把 \(Q\) 精确送到 \(Q'\)，必有 \(r=1\)，这证明单射。
反过来，给定射影 transporter，先选矩阵代表
\(M\in\operatorname{GL}_2(K)\)，再逐项取唯一立方根得到
\(h\in\operatorname{GL}_2(k)\)。此时 \(h\star Q=\mu Q'\)；再以唯一标量
\(\mu^{-1}I_2\) 修正，即得精确 transporter。证毕。

因此非零 \(Q\) 的轨道问题先是
\(\operatorname{PGL}_2(K)\backslash\mathbf P^1(k)\)，而精确固定一个
\(Q\) 后的纤维商恰由相应射影稳定子控制。

## 3. Möbius 轨道的完整分类

下文在仿射坐标中把 Möbius 变换写为
\(t\mapsto(at+b)/(ct+d)\)。从列坐标 \([A:D]=[1:t]\) 直接得到的公式是
\(t\mapsto(z+wt)/(x+yt)\)；只需重命名四个矩阵条目，二者给出同一全体
分式线性变换，故轨道与稳定子计算完全相同。

### 定理 3.1（\(\mathbf P^1(k)\) 上的轨道）

\(\operatorname{PGL}_2(K)\) 在 \(\mathbf P^1(k)\) 上的轨道是：

1. 唯一的有理轨道 \(\mathbf P^1(K)\)；
2. 对每个 \(L\in\mathcal I_3(k/K)\)，唯一的非有理轨道
   \(L\setminus K\)。

而且 \(\operatorname{PGL}_2(K)\) 在每个 \(L\setminus K\) 上
**锐传递**：任意两点之间恰有一个 Möbius 变换。

#### 证明：次数与轨道不变量

若 \(t\in k\setminus K\)，则 \(t\) 满足

\[
X^3-t^3\in K[X].
\]

该三次多项式若可约便有一次因子，因而在 \(K\) 中有根；Frobenius
单射随即推出 \(t\in K\)，矛盾。因此

\[
[K(t):K]=3,
\]

且 \(K(t)/K\) 是纯不可分扩张。Möbius 变换及其逆变换都以 \(K\) 为
系数，所以

\[
K\!\left(\frac{at+b}{ct+d}\right)=K(t).
\]

故嵌入中间域 \(K(t)\) 是轨道不变量。

#### 证明：同一 \(L\setminus K\) 内的显式传递性

令 \(s=t^3\in K\)，则 \(1,t,t^2\) 是 \(L/K\) 的一组基。任取

\[
u=u_0+u_1t+u_2t^2\in L\setminus K,
\qquad
u_i\in K,\quad (u_1,u_2)\ne(0,0).
\]

定义

\[
\begin{aligned}
a&=u_1^2-u_0u_2,&
b&=u_0u_1-su_2^2,\\
c&=-u_2,&
d&=u_1,
\end{aligned}
\qquad
N:=u_1^3-su_2^3.
\]

若 \(N=0\) 且 \(u_2\ne0\)，则
\(s=(u_1/u_2)^3\in K^3\)，于是 \(t=u_1/u_2\in K\)，矛盾；若
\(u_2=0\)，则 \(N=u_1^3\ne0\)。所以

\[
ad-bc=N\ne0.
\]

同时 \(ct+d\ne0\)，否则 \(c\ne0\) 且 \(t=-d/c\in K\)。在关系
\(t^3=s\) 下直接展开得到

\[
\boxed{u=\frac{at+b}{ct+d}.}
\]

因此 \(L\setminus K\) 是一个轨道。

#### 证明：唯一性

若

\[
\frac{at+b}{ct+d}=t,
\]

则

\[
ct^2+(d-a)t-b=0.
\]

由 \(1,t,t^2\) 的 \(K\)-线性无关性，\(c=b=0,d=a\)。矩阵在
\(\operatorname{PGL}_2(K)\) 中就是恒等元。稳定子平凡，故上述
transporter 唯一。证毕。

### 推论 3.2（非有理 \(Q\) 的精确 \(k\)-点稳定子）

若 \(t\notin K\)，则

\[
\boxed{
\operatorname{Stab}_{H(k)}^{\mathrm{exact}}(1,t)=\{I_2\}.}
\]

这是引理 2.1 与定理 3.1 的直接结论。

## 4. 三类纤维

### 4.1 \(Q=0\)

子空间

\[
M=\{(0,B,C,0)\}
\]

上的作用为

\[
(B,C)\longmapsto(aB-bC,-cB+dC).
\]

矩阵

\[
\begin{pmatrix}a&-b\\-c&d\end{pmatrix}
\]

遍历全部 \(\operatorname{GL}_2(k)\)，所以 \(M\) 只有零与非零两个轨道。

### 4.2 有理射影 \(Q\)

\(\operatorname{PGL}_2(K)\) 对 \(\mathbf P^1(K)\) 传递；由引理 2.1 可把
任意该层向量精确规范到 \(Q_0=(1,0)\)。其精确 \(k\)-点稳定子是

\[
\operatorname{Stab}_{H(k)}(Q_0)
=\left\{
\begin{pmatrix}p&q\\0&p^2\end{pmatrix}:
p\in k^\times,\ q\in k
\right\}.
\]

在纤维 \(Q^{-1}(Q_0)\) 上，残余作用恰为

\[
\boxed{(B,C)\longmapsto(pB-qC,p^2C).}
\]

于是：

- \(C=0,B=0\) 给 \((1,0,0,0)\)；
- \(C=0,B\ne0\) 给 \((1,1,0,0)\)；
- \(C\ne0\) 时先取 \(q=pB/C\) 消去 \(B\)，随后 \(C\) 只按平方缩放，
  因而由 \(k^\times/(k^\times)^2\) 唯一分类。

这一步完全不需要 \(k\) perfect。

### 4.3 非有理射影 \(Q\)

给定 \(L\in\mathcal I_3(k/K)\) 并固定 \(t_L\in L\setminus K\)。定理
3.1 把该射影轨道规范到 \([1:t_L]\)，引理 2.1 再唯一地把向量本身规范到
\((1,t_L)\)。由于推论 3.2 的精确 \(k\)-点稳定子是恒等元，纤维中没有
剩余 \(k\)-点作用。因此

\[
\boxed{
\{\text{严格轨道，射影 }Q\text{ 对应 }L\}
\simeq k^2,\qquad
(B,C)\longleftrightarrow(1,B,C,t_L).}
\]

这证明第 0 节表格的存在性与唯一性。

## 5. \(k\)-点结论不能提升成“稳定子群概形平凡”

令 \(R=k[\varepsilon]/(\varepsilon^2)\)，写

\[
h=I_2+\varepsilon
\begin{pmatrix}\alpha&\beta\\\gamma&\zeta\end{pmatrix}.
\]

在特征 \(3\) 中 \(h^{[3]}=I_2\)，而

\[
\det(h)^{-1}=1-\varepsilon(\alpha+\zeta).
\]

故对任意非零 \(Q\)，固定 \(Q\) 的一阶条件只是

\[
\alpha+\zeta=0.
\]

特别地，对非有理 \(Q=(1,t)\)，虽然精确 \(k\)-点稳定子只有恒等元，仍有

\[
\boxed{
\operatorname{Lie}\!\left(
\underline{\operatorname{Stab}}_H(Q)
\right)=\mathfrak{sl}_2(k).}
\]

所以稳定子群概形绝不平凡。再把标量扩张到 perfect closure 后，任意非零
\(Q\) 都可规范到 \((1,0)\)，其约化几何稳定子由

\[
\begin{pmatrix}p&q\\0&p^2\end{pmatrix},
\qquad p\ne0,
\]

参数化，维数为 \(2\)。这与恒等点处三维的 Lie 代数一起明确说明该稳定子
群概形非光滑、非约化。

对完整向量 \(T=(1,B,C,t)\)，一阶固定条件进一步为

\[
\begin{aligned}
\zeta&=-\alpha,\\
\gamma+\alpha B-\beta C&=0,\\
-\gamma B-\alpha C+\beta t&=0.
\end{aligned}
\]

消去 \(\gamma,\zeta\) 后只剩

\[
\alpha(B^2-C)+\beta(t-BC)=0.
\]

这是两个变量中的至多一个线性方程，故完整向量的稳定子 Lie 代数也至少
一维。因而：

- 严格轨道集合的非有理纤维确实是无商的集合 \(k^2\)；
- quotient stack 的相应纤维仍携带非约化稳定子，不能写成普通
  \(\mathbb A_k^2\)。

若回到原作用
\(\operatorname{GL}_2\times\mathbb G_m\curvearrowright\Gamma^3\)，其轨道集合
与本 twisted \(H\)-作用相同，但稳定子包含作用核
\(\{(rI_2,r^{-3})\}\simeq\mathbb G_m\)。因此“非有理稳定子
\(k\)-点平凡”只针对本文件的 twisted \(\operatorname{GL}_2(k)\)；对任意
非有理完整 tensor \(T=(1,B,C,t_L)\)，原群的 \(k\)-点稳定子恰等于这个
ineffective kernel。

## 6. 两个函数域例子

### 6.1 \(k=\mathbb F_3(u)\)

此时

\[
K=\mathbb F_3(u^3),\qquad [k:K]=3.
\]

所以 \(\mathcal I_3(k/K)=\{k\}\)。全部非有理射影 \(Q\) 只有一个轨道，
但其完整 tensor 轨道仍由 \((B,C)\in k^2\) 两参数逐点区分。

### 6.2 \(k=\mathbb F_3(u,v)\)

此时

\[
K=\mathbb F_3(u^3,v^3),\qquad [k:K]=9,
\]

而 \(K(u)\) 与 \(K(v)\) 是两个不同的三次中间域。用 \(K\)-基

\[
\{u^iv^j:0\le i,j<3\}
\]

即可看出二者不同。因此 \([1:u]\) 与 \([1:v]\) 不在同一
\(\operatorname{PGL}_2(K)\)-轨道。这说明参数必须记录嵌入中间域，不能只写
“一个纯不可分三次扩张类型”。

## 7. 可复现检查与证明边界

在当前目录运行：

~~~powershell
python .\CodexAIGC.verify_imperfect_char3_rankzero.py
python .\CodexAIGC.verify_imperfect_char3_rankzero.py --check-only
~~~

验证器执行：

1. twisted 坐标公式与 \(Q/M\) 子商公式的符号恒等式；
2. Möbius 显式 transporter 在 \(t^3=s\) 下的符号恒等式；
3. \(\mathbb F_3\) 的全部 \(3^4=81\) 个 tensor 和全部
   \(\operatorname{GL}_2(\mathbb F_3)\) 轨道回归；
4. \(\mathbb F_3(u)/\mathbb F_3(u^3)\) 上的确定性函数域样例；
5. 非有理 \(Q\) 的 \(k\)-点稳定子系数比较，以及群概形 Lie 条件。

有限域与函数域程序是回归证书，不替代第 2--5 节的一般域证明。分类只针对
严格 \(k\)-点轨道；完整稳定子群概形的逐参数同构类型不在本文件中分类。
