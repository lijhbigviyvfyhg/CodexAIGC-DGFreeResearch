# 权重 \(\{2,2n-1,2n\}\) 的三层 DG 边界：完整约化、coproduct 消去与标量 \(\mathbf F_2\) 分类

## 0. 结论、范围与评级

固定任意域 \(k\)、整数 \(n\ge 2\)，以及有限维分次向量空间

\[
V=X\oplus Z\oplus Y,
\qquad |X|=2,
\quad |Z|=2n-1,
\quad |Y|=2n.
\]

本文研究 connected cochain associative tensor DG algebra

\[
A=(T(V),d),\qquad |d|=1,
\]

及保持单位、内部次数与 differential 的严格 DG 代数同构。所有 tensor words
均为有序非交换词。

本文得到四项结果。

1. 对任意域和任意有限维 \(X,Z,Y\)，完整列出 differential 的全部允许项、
   \(d^2=0\) 的全部自由词分量方程，以及完整分次三角自同构作用。
2. 对每个 \(n\ge2\)，线性生成元复形的 contractible summands 都能与非线性
   项同时严格消去。完整不变量是两个 disk multiplicities 与线性复形同调上
   的 reduced 三色 multioperator datum。角点 \(n=2\) 的消元必须使用
   \(Z^{\otimes2}\) 符号方程；只做普通链复形分裂并不够。
3. 在 \(k=\mathbf F_2\) 且
   \(\dim X=\dim Z=\dim Y=1\) 时，\(n\ge3\) 的严格同构类与 \(n\) 无关，
   恰有 \(7\) 个；角点 \(n=2\) 恰有 \(8\) 个。
4. coproduct 在 reduced 参数上是精确的 pure-block direct sum；family 对
   ambient coproduct factors 封闭。把 reduced datum 对偶成有限三色
   multioperator algebra 后，已证明的 centroid/Fitting--Krull--Schmidt 核心
   可直接应用，故每个固定 \(n\) 的整个 family 都有 ambient
   Krull--Schmidt 与 cancellation。一维表中，\(n\ge3\) 有 \(4\) 个不可分解
   类、\(3\) 个可分解类；\(n=2\) 有 \(4\) 个不可分解类、\(4\) 个可分解类。

评级建议：重要性 \(5/5\)，与 Q002 的相关程度 \(5/5\)。一般参数方程、完整
约化与 coproduct cancellation 为证明等级 A；标量
\(\mathbf F_2\) 表由手证和两个互不 import 的程序逐项核验。

> **逻辑声明。** 原 \(m\ge3\) normal form 中的 \(dY=0\) 在 \(m=2\) 确实
> 失效，但这不等于 cancellation 失效。本文用更大的三色 reduced datum
> 代替旧 two-layer datum，并据此重新证明 cancellation；没有把 normal-form
> 失败误当成反例。

## 1. 权重审计：所有允许项

记 \(T(V)_w\) 为内部权重 \(w\) 的齐次部分。对每个 \(n\ge2\)，有

\[
T(V)_2=X,
\qquad
T(V)_{2n-1}=Z,
\qquad
T(V)_{2n}=Y\oplus X^{\otimes n},
\]

以及

\[
T(V)_{2n+1}=X\otimes Z\oplus Z\otimes X.
\]

最后一个等式是 \(m=2\) 的真实新现象：

\[
2+(2n-1)=2n+1.
\]

当 \(n\ge3\) 时 \(T(V)_3=0\)；当 \(n=2\) 时

\[
T(V)_3=Z.
\]

因此存在唯一线性映射

\[
L:Z\to Y,
\qquad
Q:Z\to X^{\otimes n},
\]

及唯一线性映射

\[
A:Y\to X\otimes Z,
\qquad
B:Y\to Z\otimes X,
\]

使

\[
dZ=L+Q,
\qquad
dY=A+B.
\]

当 \(n\ge3\) 时 \(dX=0\)。当 \(n=2\) 时还存在且只存在一个额外参数

\[
C:X\to Z,
\qquad dX=C.
\]

没有遗漏其他词。只含 \(X\) 的词权重为偶数；含 \(Z\) 的目标权重
\(2n+1\) 词必须再含恰好一个 \(X\)；任何含 \(Y\) 的非线性词或含两个
\(Z\) 的词都过重。

## 2. \(n\ge3\)：任意域上的完整 \(d^2\) 方程

此时

\[
dX=0,
\qquad dZ=L+Q,
\qquad dY=A+B.
\]

由于 \(|X|=2\) 为偶数而 \(|Z|=2n-1\) 为奇数，graded Leibniz rule 为

\[
d(xz)=x\,d(z),
\qquad
d(zx)=d(z)x
\]

（这里 \(dx=0\)）。逐个自由词 summand 分离，得到：

\[
\boxed{
AL=0,
\qquad
BL=0,
}
\tag{2.1}
\]

\[
\boxed{
(\operatorname{id}_X\otimes L)A=0,
\qquad
(L\otimes\operatorname{id}_X)B=0,
}
\tag{2.2}
\]

\[
\boxed{
(\operatorname{id}_X\otimes Q)A
+(Q\otimes\operatorname{id}_X)B=0.
}
\tag{2.3}
\]

这里各式的来源分别是：

- \(d^2Z\) 的 \(X\otimes Z\) 与 \(Z\otimes X\) 分量给出 (2.1)；
- \(d^2Y\) 的 \(X\otimes Y\) 与 \(Y\otimes X\) 分量给出 (2.2)；
- \(d^2Y\) 的 \(X^{\otimes(n+1)}\) 分量给出 (2.3)。

这些 target summands 在自由代数中彼此独立，所以五个显示方程既必要又充分。
式 (2.3) 中是普通加号；在特征 \(2\) 时它成为 XOR cancellation，在其他
特征中仍保留系数符号。

## 3. 角点 \(n=2\)：任意域上的完整 \(d^2\) 方程

现在

\[
|X|=2,
\qquad |Z|=3,
\qquad |Y|=4,
\]

并且

\[
dX=C,
\qquad dZ=L+Q,
\qquad dY=A+B,
\]

其中 \(Q:Z\to X\otimes X\)。完整方程为

\[
\boxed{
LC=0,
\qquad
QC=0,
}
\tag{3.1}
\]

\[
\boxed{
AL+(\operatorname{id}_X\otimes C)Q=0,
}
\tag{3.2}
\]

\[
\boxed{
BL+(C\otimes\operatorname{id}_X)Q=0,
}
\tag{3.3}
\]

\[
\boxed{
(C\otimes\operatorname{id}_Z)A
-(\operatorname{id}_Z\otimes C)B=0,
}
\tag{3.4}
\]

\[
\boxed{
(\operatorname{id}_X\otimes L)A=0,
\qquad
(L\otimes\operatorname{id}_X)B=0,
}
\tag{3.5}
\]

\[
\boxed{
(\operatorname{id}_X\otimes Q)A
+(Q\otimes\operatorname{id}_X)B=0.
}
\tag{3.6}
\]

推导如下。首先 \(d^2X=(L+Q)C\)，其 \(Y\) 与 \(X^{\otimes2}\) 分量给出
(3.1)。其次

\[
d(Qz)=(C\otimes\operatorname{id}_X)Q(z)
+(\operatorname{id}_X\otimes C)Q(z),
\]

所以 \(d^2Z\) 的 \(XZ\) 与 \(ZX\) 分量分别给出 (3.2)、(3.3)。最后

\[
d(xz)=C(x)z+x(L+Q)(z),
\]

而 \(|z|=3\) 为奇数，故

\[
d(zx)=(L+Q)(z)x-zC(x).
\]

按 \(Z^{\otimes2}\)、\(X\otimes Y\)、\(Y\otimes X\) 与
\(X^{\otimes3}\) 分量分离，正好得到 (3.4)--(3.6)。特别地，(3.4) 的
负号不能在任意特征下删除；只在特征 \(2\) 时正负相同。

## 4. 完整 graded triangular automorphism 与作用

任意保持单位和内部次数的分次代数同构唯一形如

\[
F(x)=P(x),
\qquad
F(z)=S(z),
\qquad
F(y)=R(y)+H(y),
\]

其中

\[
P\in GL(X),
\quad S\in GL(Z),
\quad R\in GL(Y),
\quad H\in\operatorname{Hom}(Y,X^{\otimes n}).
\]

原因是 weight \(2\) 与 \(2n-1\) 没有非线性词，而 weight \(2n\) 恰为
\(Y\oplus X^{\otimes n}\)。所以 \(H\) 已列出全部 nonlinear triangular
terms。

设 \(F:A(C,L,Q,A,B)\to A(C',L',Q',A',B')\) 满足
\(d'F=Fd\)。对每个 \(n\ge2\)，都有

\[
\boxed{
L'=RLS^{-1},
\qquad
Q'=(P^{\otimes n}Q+HL)S^{-1}.
}
\tag{4.1}
\]

当 \(n\ge3\) 时，\(C=C'=0\)，并且

\[
\boxed{
A'=(P\otimes S)AR^{-1},
\qquad
B'=(S\otimes P)BR^{-1}.
}
\tag{4.2}
\]

当 \(n=2\) 时，

\[
\boxed{
C'=SCP^{-1},
}
\tag{4.3}
\]

以及

\[
\boxed{
A'=\bigl((P\otimes S)A
-(\operatorname{id}_X\otimes C')H\bigr)R^{-1},
}
\tag{4.4}
\]

\[
\boxed{
B'=\bigl((S\otimes P)B
-(C'\otimes\operatorname{id}_X)H\bigr)R^{-1}.
}
\tag{4.5}
\]

式 (4.4)--(4.5) 的修正项来自

\[
d'H(y)=
(C'\otimes\operatorname{id}_X)H(y)
+(\operatorname{id}_X\otimes C')H(y).
\]

因此在角点 \(n=2\)，三角换元会同时改变 \(Q,A,B\)；忽略这个 coupling
会得到错误的 orbit。

## 5. 任意 \(n\ge2\) 的完整 homology reduction

### 5.1 线性复形与内在 residual datum

把 \(C=0\) 约定用于 \(n\ge3\)。由 (3.1) 或平凡性，生成元的线性部分组成
复形

\[
X\xrightarrow{\ C\ }Z\xrightarrow{\ L\ }Y.
\tag{5.1}
\]

记

\[
H_2=\ker C,
\qquad
H_3=\ker L/\operatorname{im}C,
\qquad
H_4=\operatorname{coker}L,
\]

以及

\[
r_2=\operatorname{rank}C,
\qquad
r_3=\operatorname{rank}L.
\]

当 \(n\ge3\) 时，这就是

\[
H_2=X,
\qquad H_3=\ker L,
\qquad H_4=\operatorname{coker}L,
\qquad r_2=0.
\]

存在内在定义的三张 residual maps

\[
q:H_3\longrightarrow H_2^{\otimes n},
\]

\[
a:H_4\longrightarrow H_2\otimes H_3,
\qquad
b:H_4\longrightarrow H_3\otimes H_2.
\tag{5.2}
\]

对 \(n\ge3\)，它们就是 \(Q|_{\ker L}\) 以及 \(A,B\) 对
\(Y/\operatorname{im}L\) 的下降。

对 \(n=2\)，令

\[
\pi:\ker L\twoheadrightarrow H_3
\]

为商映射。若 \(z\in\ker L\)，(3.2)--(3.3) 给出

\[
(\operatorname{id}_X\otimes C)Qz=0,
\qquad
(C\otimes\operatorname{id}_X)Qz=0,
\]

故 \(Qz\in H_2\otimes H_2\)；又由 \(QC=0\)，\(Q\) 在
\(\operatorname{im}C\) 上为零。因此

\[
q([z])=Qz
\]

良定义。

由 (3.5)，

\[
A(Y)\subset X\otimes\ker L,
\qquad
B(Y)\subset\ker L\otimes X.
\]

对 (3.4) 施 \(\operatorname{id}_Z\otimes\pi\)，得到

\[
(C\otimes\pi)A=0;
\]

因此 \((\operatorname{id}_X\otimes\pi)A\) 实际落在
\(H_2\otimes H_3\)。又对 \(y=Lz\)，(3.2) 给出

\[
(\operatorname{id}_X\otimes\pi)A(Lz)
=-(\operatorname{id}_X\otimes\pi C)Qz=0.
\]

所以

\[
a([y])=(\operatorname{id}_X\otimes\pi)A(y)
\]

在 \(H_4\) 上良定义。完全对称地，对 (3.4) 施
\(\pi\otimes\operatorname{id}_Z\)，得到

\[
b([y])=(\pi\otimes\operatorname{id}_X)B(y)
\in H_3\otimes H_2.
\]

三角换元对 \(A,B\) 的改变量分别经过 \(C\) 落入
\(\operatorname{im}C\)，故被 \(\pi\) 杀掉；所以 \(q,a,b\) 不依赖所选
representatives 或 triangular gauge，并在严格同构下自然。

对最后一个 \(d^2\) 方程取同调，得到唯一 residual relation

\[
\boxed{
(\operatorname{id}_{H_2}\otimes q)a
+(q\otimes\operatorname{id}_{H_2})b=0.
}
\tag{5.3}
\]

### 5.2 显式同时消元

定义 degree \(s\) 的 disk

\[
D_s=(T(ku_s\oplus kv_{s+1}),d),
\qquad du_s=v_{s+1},
\quad dv_{s+1}=0.
\]

同时定义 degree \(s\) 的 sphere

\[
S_s=(T(ks_s),0),
\qquad |s_s|=s.
\]

对 \(n=2\)，任选线性复形 (5.1) 的分裂

\[
X=H\oplus U,
\]

\[
Z=I\oplus K\oplus V,
\qquad I=\operatorname{im}C,
\quad \ker L=I\oplus K,
\]

\[
Y=J\oplus W,
\qquad J=\operatorname{im}L,
\]

使

\[
C|_U:U\xrightarrow{\sim}I,
\qquad
L|_V:V\xrightarrow{\sim}J.
\]

这里 \(H\cong H_2\)、\(K\cong H_3\)、\(W\cong H_4\)。先取三角项
\(H^{(0)}:Y\to X^{\otimes2}\)，满足

\[
H^{(0)}(Lv)=-Q(v),
\qquad H^{(0)}(W)=0.
\]

由 (4.1)，它消去 \(Q|_V\)。随后 (3.2)--(3.3) 说明变换后的 \(A,B\)
在 \(J\) 上均为零，故 \(V\to J\) 的 \(D_3^{r_3}\) block 脱耦。

现在只看 \(W\) 上的剩余项。按上述分裂写

\[
A=A_{HI}+A_{HK}+A_{UI}+A_{UK},
\]

\[
B=B_{IH}+B_{IU}+B_{KH}+B_{KU}.
\]

把 (3.4) 分别投影到 \(I\otimes K\)、\(K\otimes I\)、\(I\otimes I\)，
得到

\[
A_{UK}=0,
\qquad
B_{KU}=0,
\]

\[
(C|_U\otimes\operatorname{id}_I)A_{UI}
=(\operatorname{id}_I\otimes C|_U)B_{IU}.
\tag{5.4}
\]

再选 \(H^{(1)}:W\to X^{\otimes2}\) 的
\(H\otimes U\)、\(U\otimes H\)、\(U\otimes U\) 分量，依次满足

\[
(\operatorname{id}_H\otimes C)H^{(1)}_{HU}=A_{HI},
\]

\[
(C\otimes\operatorname{id}_H)H^{(1)}_{UH}=B_{IH},
\]

\[
(\operatorname{id}_U\otimes C)H^{(1)}_{UU}=A_{UI}.
\]

兼容式 (5.4) 保证最后一个选择同时满足

\[
(C\otimes\operatorname{id}_U)H^{(1)}_{UU}=B_{IU}.
\]

令 \(H^{(1)}|_J=0\)。由 (4.4)--(4.5)，这次换元恰好消去所有含
contractible pair \(U,I\) 的 \(A,B\) 分量，而且不重新引入 \(Q|_V\) 或
\(J\) 上的项。最终只剩

\[
q:K\to H^{\otimes2},
\qquad
a:W\to H\otimes K,
\qquad
b:W\to K\otimes H.
\]

当 \(n\ge3\) 时，同一论证更短：\(C=0\)，(2.1)--(2.2) 已经说明
\(A,B\) 在 \(\operatorname{im}L\) 上为零且像落
\(X\otimes\ker L\)、\(\ker L\otimes X\)；只需用
\(H(Lv)=-Q(v)\) 消去 \(Q\) 在 \(\ker L\) 的补空间上的值。

### 5.3 完整 normal form 与严格同构不变量

令

\[
N_n(H_2,H_3,H_4;q,a,b)
\]

表示 reduced tensor DG algebra

\[
dH_2=0,
\qquad
dh_3=q(h_3),
\qquad
dh_4=a(h_4)+b(h_4),
\]

其中三张 map 满足 (5.3)。上面的显式消元给出

\[
\boxed{
A\cong
D_2^{\,r_2}
*_kD_{2n-1}^{\,r_3}
*_kN_n(H_2,H_3,H_4;q,a,b),
}
\tag{5.5}
\]

其中 \(r_2=0\) 当 \(n\ge3\)。

分裂本身不唯一；唯一的是内在数据

\[
\boxed{
r_2,
\quad r_3,
\quad
\bigl[(H_2,H_3,H_4;q,a,b)\bigr].
}
\tag{5.6}
\]

方括号表示在

\[
GL(H_2)\times GL(H_3)\times GL(H_4)
\]

下的线性 strict isoclass。必要性来自第 5.1 节的内在下降；充分性来自分别
选择 disk bases，再把 reduced datum isomorphism 与 disk isomorphisms 作
free product。完成 reduction 后，剩余三角项
\(H_4\to H_2^{\otimes n}\) 因 \(dH_2=0\) 而对 \(q,a,b\) 的作用平凡，
所以它不会遗漏额外 orbit identifications。

这才是 \(m=2\) 的正确 normal form。它一般不能继续缩成只有
\((H_2,H_3,q)\) 的 two-layer datum，因为 \(a,b\) 是真实严格同构不变量。

## 6. \(\mathbf F_2\) 标量分类：\(n\ge3\) 的七轨

现在取

\[
X=\mathbf F_2x,
\qquad Z=\mathbf F_2z,
\qquad Y=\mathbf F_2y.
\]

写

\[
dz=ly+qx^n,
\qquad
dy=axz+bzx,
\qquad l,q,a,b\in\mathbf F_2.
\]

第 2 节方程化为

\[
al=0,
\qquad bl=0,
\qquad q(a+b)=0.
\tag{6.1}
\]

标量线性群全为平凡群；唯一可能的非平凡三角换元是

\[
y\longmapsto y+h x^n,
\qquad h\in\mathbf F_2,
\]

其作用为

\[
(l,q,a,b)\longmapsto(l,q+hl,a,b).
\tag{6.2}
\]

于是 \(16\) 个 raw 参数点中有 \(8\) 个 square-zero 点，分成下列 \(7\) 轨：

| 代号 | \(dx\) | \(dz\) | \(dy\) | orbit size | strict free-product 状态 |
|---|---|---|---|---:|---|
| \(N_0\) | \(0\) | \(0\) | \(0\) | 1 | \(S_2*S_{2n-1}*S_{2n}\) |
| \(N_A\) | \(0\) | \(0\) | \(xz\) | 1 | 不可分解 |
| \(N_B\) | \(0\) | \(0\) | \(zx\) | 1 | 不可分解 |
| \(N_{AB}\) | \(0\) | \(0\) | \(xz+zx\) | 1 | 不可分解 |
| \(N_Q\) | \(0\) | \(x^n\) | \(0\) | 1 | \((T(x,z),dz=x^n)*S_{2n}\) |
| \(N_{QAB}\) | \(0\) | \(x^n\) | \(xz+zx\) | 1 | 不可分解 |
| \(N_L\) | \(0\) | \(y\) | \(0\) | 2 | \(S_2*D_{2n-1}\) |

最后一轨的另一个 raw member 是 \(dz=y+x^n\)。表中四个“不可分解”均是
相对于全部有限正权 tensor DG algebras 的 strict coproduct：任何分解都会在
indecomposable quotient 上把三个一维权重空间作非平凡 partition；检查 orbit
内全部三角 lifts 后，每个显示 differential 的依赖 hyperedge 都跨越该
partition。

轨道表只依赖标量方程 (6.1)，因此对每个 \(n\ge3\) 完全相同；词 \(x^n\) 的
长度随 \(n\) 改变，但 orbit combinatorics 不变。

## 7. \(\mathbf F_2\) 标量分类：角点 \(n=2\) 的八轨

写

\[
dx=cz,
\qquad
dz=ly+qx^2,
\qquad
dy=axz+bzx.
\]

第 3 节八个向量方程在标量情形化为

\[
lc=0,
\quad qc=0,
\quad al+cq=0,
\quad bl+cq=0,
\]

\[
c(a+b)=0,
\quad al=0,
\quad bl=0,
\quad q(a+b)=0.
\tag{7.1}
\]

三角换元 \(y\mapsto y+h x^2\) 的完整作用是

\[
(c,l,q,a,b)
\longmapsto
(c,l,q+hl,a+hc,b+hc).
\tag{7.2}
\]

所以 \(32\) 个 raw 点中有 \(10\) 个 square-zero 点，分成 \(8\) 轨：

| 代号 | \(dx\) | \(dz\) | \(dy\) | orbit size | strict free-product 状态 |
|---|---|---|---|---:|---|
| \(C_0\) | \(0\) | \(0\) | \(0\) | 1 | \(S_2*S_3*S_4\) |
| \(C_A\) | \(0\) | \(0\) | \(xz\) | 1 | 不可分解 |
| \(C_B\) | \(0\) | \(0\) | \(zx\) | 1 | 不可分解 |
| \(C_{AB}\) | \(0\) | \(0\) | \(xz+zx\) | 1 | 不可分解 |
| \(C_Q\) | \(0\) | \(x^2\) | \(0\) | 1 | \((T(x,z),dz=x^2)*S_4\) |
| \(C_{QAB}\) | \(0\) | \(x^2\) | \(xz+zx\) | 1 | 不可分解 |
| \(C_L\) | \(0\) | \(y\) | \(0\) | 2 | \(S_2*D_3\) |
| \(C_C\) | \(z\) | \(0\) | \(0\) | 2 | \(D_2*S_4\) |

\(C_L\) 的另一个 member 为 \(dz=y+x^2\)；\(C_C\) 的另一个 member 为

\[
dx=z,
\qquad dy=xz+zx,
\]

二者分别由同一个三角换元产生。角点比稳定表多出的正是 \(C_C\) disk 轨。

## 8. Colored higher datum 与 quotient 描述

固定维数 profile 后，第 2 或第 3 节方程定义一个有限维仿射
square-zero-derivation locus。完整严格同构类是这个 locus 在三角群

\[
\mathcal G_n=
\bigl(GL(X)\times GL(Z)\times GL(Y)\bigr)
\ltimes\operatorname{Hom}(Y,X^{\otimes n})
\]

下的 orbit；第 4 节给出精确作用。这比仅取 \(k\)-points 的粗 orbit 数更强：
若研究 stabilizer 或 families，应保留 quotient stack

\[
[\operatorname{SqDer}_n(X,Z,Y)/\mathcal G_n].
\]

原始参数有限维对偶后，成为一个带 unary arrow \(L^*\)、仅在 \(n=2\) 时
可能非零的 unary arrow \(C^*\)，以及三个高元 operations 的三色
nonsymmetric multioperator datum：

\[
C^*:Z^*\to X^*,
\qquad
L^*:Y^*\to Z^*,
\]

\[
Q^*:(X^*)^{\otimes n}\to Z^*,
\qquad
A^*:X^*\otimes Z^*\to Y^*,
\qquad
B^*:Z^*\otimes X^*\to Y^*.
\]

第 2--3 节关系正是所有允许的两层有根组合树之间的 quadratic relations。
不过原始 strict isomorphism 还包含 \(H\) 的三角 gauge；在没有先作第 5 节
reduction 时，不能把问题误写成只按线性
\(GL(X)\times GL(Z)\times GL(Y)\) 取商。

对 reduced datum 作对偶，令

\[
U=H_2^*,
\qquad R=H_3^*,
\qquad V=H_4^*.
\]

三张 map 变成

\[
\mu:U^{\otimes n}\to R,
\qquad
\alpha:U\otimes R\to V,
\qquad
\beta:R\otimes U\to V,
\]

且唯一恒等式为

\[
\boxed{
\alpha\bigl(u_0,\mu(u_1,\ldots,u_n)\bigr)
+\beta\bigl(\mu(u_0,\ldots,u_{n-1}),u_n\bigr)=0.
}
\tag{8.1}
\]

这是有限三色 non-symmetric operad algebra，也可称 finite colored
multioperator algebra 或 hyperquiver datum；它不是普通 quiver
representation。若人为把 \(U^{\otimes n}\) 当作新顶点，
\((U_1\oplus U_2)^{\otimes n}\) 的 mixed summands 会使普通 quiver 直和不再
对应 DG coproduct。

第 5 节给出 reduced DG **同构类**与这类三色 datum 的线性同构类的一一对应。
这里故意不声称 groupoid 等价：即使 \(C=L=0\)，任意
\(H:H_4\to H_2^{\otimes n}\) 仍给非平凡 strict DG automorphism，但它在
\((q,a,b)\) 上作用平凡。因此 quotient stack 的 stabilizer 比三色 datum 的
线性 stabilizer 多一个幺幂核；同构类与 coproduct factor 多重集则不受影响。

## 9. Coproduct、ambient Krull--Schmidt 与 cancellation

本节的 coproduct 是 connected unital DG \(k\)-algebras 中在 \(k\) 上
amalgamated 的 free product。若两个对象的参数带下标 \(1,2\)，则 coproduct
的生成空间为

\[
X=X_1\oplus X_2,
\qquad Z=Z_1\oplus Z_2,
\qquad Y=Y_1\oplus Y_2.
\]

其 \(C,L\) 是 block direct sum；\(Q\) 把 \(Z_i\) 送入纯 block
\(X_i^{\otimes n}\)；\(A,B\) 分别把 \(Y_i\) 送入
\(X_i\otimes Z_i\)、\(Z_i\otimes X_i\)。嵌入到总 tensor powers 后，所有
mixed words 的系数均为零。这是同构类 coproduct 的精确参数化，不是普通向量
空间直和对 tensor target 的误认。

若 family 内对象在全部有限正权 tensor DG algebras 中分解为 free product，
则

\[
Q(A)=A_+/(A_+)^2
\]

对 free product 可加。因而每个 factor 的 generator support 仍包含于
\(\{2,2n-1,2n\}\)：该 family 对 ambient factors 封闭。

第 5 节给出

\[
r_i(A_1*A_2)=r_i(A_1)+r_i(A_2)
\qquad(i=2,3),
\]

以及 reduced colored datum 的 pure-block sum。这里 \(r_2=0\) 当 \(n\ge3\)。
所以 disk multiplicities 与 reduced 部分在 coproduct 下分别可加。

### 9.1 Reduced datum 的 Krull--Schmidt

把第 8 节的 operations 延拓到

\[
E=U\oplus R\oplus V
\]

上，并规定颜色不匹配时为零；再加入三个颜色投影。由所有 operations 的 partial
operators 与颜色投影生成一个有限维作用环。它的 submodules 恰是 colored
multioperator ideals：若一个 multilinear operation 的任一输入属于 ideal，
输出仍属于 ideal。若 \(E=I\oplus J\) 是两个 ideals 的直和，则含来自两个
summands 的 mixed inputs 的 operation 同时属于 \(I\) 与 \(J\)，故为零；所以
ideal direct sum 正是 pure-block sum。

此前对 finite colored multioperator algebras 已证明的
centroid/Fitting--Krull--Schmidt 核心在这里原样适用。为使调用边界明确，证明
只用以下事实：

1. 总向量空间有限维，故 ideals 满足升链与降链条件；
2. 不可分解 ideal 的 centroid endomorphism 对每个元素作 Fitting 分解，因而
   centroid 是 local ring；
3. 两套 ideal decompositions 的 canonical projections 是 centroid 元，同时
   是真实的 operation homomorphisms；
4. 恒等映射写成这些 projection restrictions 之和后，local-ring 论证迫使至少
   一个 summand restriction 可逆，从而得到真正的 colored-operation
   isomorphism，而不只是作用环 module isomorphism。

关系 (8.1) 不妨碍此论证：它对子 ideals 与 pure-block direct sums 都封闭。
因此每个 reduced datum 有有限的不可分解 ideal 分解，且不可分解同构类的
多重集唯一。

这里没有把 support \(\{2,2n-1,2n\}\) 误当成 generator-separated，也没有
直接调用 generator-separated 的 support 命题；该 support 的确允许
\(2+(2n-1)=2n+1\)。本文只重用并在上面重述其有限 multioperator
centroid 核心。能够这样做的关键是：第 5 节已经消去线性 contractible
blocks，而 reduced 情形的全部 triangular \(H\) 对 differential 参数作用平凡，
所以 strict 同构类与分解数据确实降到线性 colored datum。

有限对偶把 ideal block decomposition 字面还原为
\(q,a,b\) 的 pure-block generator splitting，所以它给出的正是 tensor DG
algebra 的 coproduct factors。剩余三角 \(H\) 虽可含 mixed \(H_2\)-words，
却不改变 reduced datum；任一 strict DG isomorphism 的线性同调部分仍诱导
colored-datum isomorphism。因此 triangular stabilizer 不会破坏因子多重集
唯一性。

### 9.2 同构类幺半群与消去

令 \(\mathcal P_n\) 表示满足 (5.3) 的有限三色 reduced data 的同构类
幺半群。上一节证明 \(\mathcal P_n\) 是不可分解 reduced classes 上的自由交换
幺半群。第 5 节的完整不变量给出

\[
\boxed{
\mathcal M(\mathfrak B_n)
\cong
\begin{cases}
\mathbf N[D_2]\times\mathbf N[D_3]\times\mathcal P_2,
&n=2,\\[2mm]
\mathbf N[D_{2n-1}]\times\mathcal P_n,
&n\ge3,
\end{cases}
}
\tag{9.1}
\]

其中 \(\mathfrak B_n\) 是 generator support 包含于
\(\{2,2n-1,2n\}\) 的固定 \(n\) family。

结合 factor heredity，可得：即使一个 \(\mathfrak B_n\) 对象的 factors 先在
全部有限正权 tensor DG algebras 中寻找，它们也自动回到 \(\mathfrak B_n\)，
且不可分解因子多重集唯一。因此这是 ambient Krull--Schmidt。

若

\[
A,B,C\in\mathfrak B_n
\]

且

\[
A*_kC\cong B*_kC,
\]

则在自由交换幺半群 (9.1) 中删去共同的 \(C\)-多重集，得到

\[
\boxed{A\cong B.}
\tag{9.2}
\]

这里三个量词都属于同一个固定 \(n\) 的 factor-closed family；本文不声称可
消去 support 在 family 外的任意公共因子。

这个证明也精确解释了边界现象：mixed \(XZ/ZX\) terms 使旧 two-layer 坐标
判据失效，却在正确的 reduced 三色 datum 中成为 \(a,b\) operations；它们不
破坏 centroid/Krull--Schmidt 机制。因此

\[
\text{旧 normal form 失败}
\quad\not\Longrightarrow\quad
\text{cancellation 失败}.
\]

## 10. 双实现有限核验与 replay

主程序完成四件事：

1. 用坐标方程筛选全部 \(16\) 或 \(32\) 个参数点；
2. 用 literal ordered words 直接计算每个生成元的 \(d^2\)，并逐点比较；
3. 用完整标量三角作用计算 orbit；
4. 枚举三个一维 indecomposable weight spaces 的所有非平凡 partitions，核对
   第 6--7 节原子表。

它在 literal 层测试 \(n=3,\ldots,8\) 的稳定性。

独立 verifier 不 import 主程序，不调用坐标 action。它用另一套字符串多项式
引擎直接检查

\[
d'F(g)=F(dg)
\]

来建立 orbit edges，保存全部 raw state 的 \(d^2\) witness，并独立核对生成元
partition。它测试 \(n=3,\ldots,10\)。

~~~powershell
python -B "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.m2_three_layer_boundary\CodexAIGC.enumerate_m2_boundary.py" --check-only
python -B "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.m2_three_layer_boundary\CodexAIGC.verify_m2_boundary_literal.py" --check-only
~~~

两条命令都应打印 `PASS`。有限计算只证明
\(\mathbf F_2\)、\((1,1,1)\) profile 的显示表与实现一致；任意域、任意维数的
方程、完整 normal form 与 cancellation 来自第 1--5、8--9 节的证明，不由
有限枚举推出。

## 11. 明确未解决项

- reduced 三色 datum 在大于一维时的显式 orbit 分类；
- quotient stack 的 stabilizer、不可约分支与 coarse/good moduli；
- 大于一维的有限域完整 orbit 与 stabilization 搜索；
- 任意特征下的标量 orbit scheme，而不只是 \(\mathbf F_2\) 的有限点集。
