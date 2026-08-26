# 一般三层权重 \(\{m,nm-1,nm\}\) 的严格分类、coproduct 与消去

## 0. 结论、范围与评级

固定任意域 \(k\)、整数 \(m\ge 3\)、\(n\ge 2\)。考虑有限维正分次生成空间

\[
V=X\oplus Z\oplus Y,\qquad
|X|=m,\quad |Z|=nm-1,\quad |Y|=nm
\]

上的 connected cochain associative tensor DG algebra

\[
A=(T(V),d),\qquad |d|=1.
\]

同构均指保持单位、内部次数和 differential 的严格 DG 代数同构。coproduct
是在 \(k\) 上 amalgamated 的 free product。令
\(\mathfrak F_{m,n}\) 表示 generator support 包含于
\(\{m,nm-1,nm\}\) 的这类对象所成的 family。

> **一般三层定理。** 每个 \(A\in\mathfrak F_{m,n}\) 唯一写成
> \[
> dX=dY=0,\qquad dZ=L(Z)+q(Z),
> \]
> 其中
> \[
> L:Z\longrightarrow Y,\qquad
> q:Z\longrightarrow X^{\otimes n}.
> \]
> 它的完整严格同构不变量是
> \[
> \boxed{
> \bigl[(X,\ker L,q|_{\ker L})\bigr],\quad
> \operatorname{rank}L,\quad
> \dim\operatorname{coker}L.
> }
> \]
> 若 \(r=\operatorname{rank}L\)、\(c=\dim\operatorname{coker}L\)，则
> \[
> \boxed{
> A\cong
> M(X,\ker L,q|_{\ker L})
> *_kD_{nm-1}^{\,r}
> *_kS_{nm}^{\,c}.
> }
> \]
> 因而 \(\mathfrak F_{m,n}\) 对 ambient coproduct factors 封闭，具有
> Krull--Schmidt 唯一分解；若
> \(A,B,C\in\mathfrak F_{m,n}\)，则
> \[
> A*_kC\cong B*_kC\quad\Longrightarrow\quad A\cong B.
> \]

评级建议：重要性 \(5/5\)，与 Q002 的相关程度 \(5/5\)，证明置信等级 A。
它把已经证明的 \(n=2\) 三层定理无损推广到每个 \(n\ge2\)，且一般证明不依赖
第 9 节的有限计算。

这里的 ambient 只表示：一个 family 对象的因子可以先在全部有限正权 tensor
DG algebras 中寻找，随后自动回到 \(\mathfrak F_{m,n}\)。消去式的三个量词
\(A,B,C\) 都限定在同一个 factor-closed family；本文不声称可以消去 support
在此三层之外的任意公共因子。

## 1. 定义与记号

对 connected augmented algebra \(A\)，写

\[
Q(A)=A_+/(A_+)^2
\]

为 indecomposable quotient。对 \(A=T(V)\) 有自然分次同构
\(Q(A)\cong V\)。严格分次代数同构必在 \(Q\) 上诱导分次线性同构。

定义 degree \(w\) 的 sphere 与 disk：

\[
S_w=(T(ks_w),0),\qquad |s_w|=w,
\]

\[
D_w=(T(kz_w\oplus ky_{w+1}),d),\qquad
dz_w=y_{w+1},\quad dy_{w+1}=0.
\]

对向量空间 \(X,K\) 及线性映射
\(\bar q:K\to X^{\otimes n}\)，定义 reduced 对象

\[
M(X,K,\bar q)=
\bigl(T(X\oplus K),d\bigr),\qquad
dX=0,\quad dk=\bar q(k),
\]

其中 \(|X|=m\)、\(|K|=nm-1\)。

符号

\[
\bigl[(X,K,\bar q)\bigr]
\]

表示 reduced strict isoclass：两个三元组等价，当且仅当存在
\(P\in GL(X)\)、\(Q_K\in GL(K)\) 使

\[
\bar q'Q_K=P^{\otimes n}\bar q.
\]

## 2. 权重算术：没有遗漏 differential 项

### 引理 2.1

当 \(m\ge3,n\ge2\) 时，

\[
T(V)_m=X,\qquad
T(V)_{nm-1}=Z,
\]

\[
T(V)_{nm}=Y\oplus X^{\otimes n},
\]

\[
T(V)_{m+1}=0,\qquad
T(V)_{nm+1}=0.
\]

### 证明

长度至少二的词的最小权重为 \(2m\)，所以权重 \(m\) 只有 \(X\)，而
\(m+1<2m\) 且没有该权重的生成元。

一个只含 \(X\) 的词具有权重 \(rm\)。它不可能等于 \(nm-1\)，因为右端模
\(m\) 余 \(-1\)；它等于 \(nm\) 当且仅当长度 \(r=n\)。任何含 \(Z\) 或
\(Y\) 且长度至少二的词，权重至少

\[
(nm-1)+m=(n+1)m-1>nm.
\]

因此权重 \(nm\) 只有线性项 \(Y\) 和有序 \(n\)-字词
\(X^{\otimes n}\)。

最后检查 \(nm+1\)。只含 \(X\) 的词不可能具有该权重，因为
\(m\nmid nm+1\)。含 \(Z\) 的非线性词至少具有权重

\[
(nm-1)+m=nm+(m-1)>nm+1,
\]

这里严格不等式正是使用 \(m\ge3\) 的位置；含 \(Y\) 的非线性词更大。又没有
weight \(nm+1\) 的生成元，所以该齐次部分为零。证毕。

由 \(|d|=1\)，引理立即给出

\[
dX=0,\qquad dY=0,\qquad dZ=L(Z)+q(Z),
\]

其中 \(L:Z\to Y\)、\(q:Z\to X^{\otimes n}\)。反过来，每一对
\((L,q)\) 都定义 square-zero differential：\(X,Y\) 均 closed，所以
\(d(Lz)=0\) 且 \(d(qz)=0\)。

这里没有隐藏 Koszul-sign 条件。对 \(q(z)\) 使用 graded Leibniz rule 时，
每一项都含某个 \(dx=0\)，故无论 \(m\) 的奇偶，结果都为零。词的 slots 始终
有序；没有把 \(X^{\otimes n}\) 换成对称幂。

## 3. 完整 graded automorphism

### 引理 3.1

每个保持单位与内部次数的分次代数自同构唯一形如

\[
X\longmapsto PX,\qquad
Z\longmapsto QZ,\qquad
Y\longmapsto RY+H(Y),
\]

其中

\[
P\in GL(X),\quad Q\in GL(Z),\quad R\in GL(Y),\quad
H\in\operatorname{Hom}(Y,X^{\otimes n}).
\]

### 证明

自由代数 map 由生成元像唯一决定。引理 2.1 表明 weight \(m\) 和
\(nm-1\) 的齐次部分分别只有 \(X,Z\)，而 weight \(nm\) 恰为
\(Y\oplus X^{\otimes n}\)。自同构在 \(Q(T(V))\cong V\) 上必须可逆，所以
三个线性对角块 \(P,Q,R\) 都可逆。反向，任意这组数据给出三角自同构；其逆仍
具有相同形式。证毕。

因此 \(H\) 已经列出全部 nonlinear triangular terms，没有遗漏其他同权
words。

## 4. 群作用与不变量的必要性

设 \(A=A(L,q)\)、\(A'=A(L',q')\)，并令上一节的 \(F(P,Q,R,H)\) 是
\(A\to A'\) 的分次代数同构。链映射等式

\[
d'F(z)=F(dz)
\]

逐个落在 \(Y\) 与 \(X^{\otimes n}\) 两个直和分量，给出

\[
L'Q=RL,\qquad
q'Q=P^{\otimes n}q+HL.
\]

等价地，

\[
\boxed{
L'=RLQ^{-1},\qquad
q'=P^{\otimes n}qQ^{-1}+HLQ^{-1}.
}
\]

令

\[
K=\ker L,\qquad C=\operatorname{coker}L.
\]

第一式说明 \(Q(K)=\ker L'\)。第二式限制到 \(K\) 后，\(HL\) 项消失，故

\[
q'Q|_K=P^{\otimes n}q|_K.
\]

所以

\[
\bigl[(X,K,q|_K)\bigr],\quad
r=\operatorname{rank}L,\quad
c=\dim C
\]

都是严格同构不变量。

## 5. 三角消元与不变量的充分性

任选向量空间分裂

\[
Z=K\oplus U,\qquad
Y=L(U)\oplus C.
\]

因为 \(K=\ker L\)，限制

\[
L|_U:U\longrightarrow L(U)
\]

是同构。定义

\[
H(Lu)=-q(u)\quad(u\in U),\qquad H(C)=0.
\]

取 \(P=Q=R=1\) 作三角换元。第 4 节的作用公式把 \(q\) 变成

\[
q'=q+HL.
\]

于是

\[
q'|_K=q|_K,\qquad q'|_U=0.
\]

因此 differential 分裂成三个互不混合的 generator blocks：

\[
(X\oplus K,\ q|_K),\qquad
(U\oplus L(U),\ L|_U),\qquad
(C,0).
\]

在 \(U,L(U),C\) 中选取基，得到

\[
A\cong
M(X,K,q|_K)
*_kD_{nm-1}^{\,r}
*_kS_{nm}^{\,c}.
\]

反过来，若两个对象的 reduced strict isoclass、\(r\) 与 \(c\) 相同，则先分别
作上述消元，再把 reduced isomorphism、\(r\) 个 disk 基与 \(c\) 个 sphere
基拼接，得到原对象之间的严格 DG 同构。故显示的三项是完整不变量。

这也排除了 stabilizer-mixing 漏洞：\(K=\ker L\) 和
\(\operatorname{coker}L\) 是内在对象；不同补空间只改变可被 \(H\) 消去的
\(q|_U\)，不会改变 reduced class。

## 6. Coproduct 同态与同构类幺半群

两个对象的 coproduct 在 generator space 上取直和：

\[
X=X_1\oplus X_2,\quad Z=Z_1\oplus Z_2,\quad Y=Y_1\oplus Y_2,
\]

且

\[
L=L_1\oplus L_2.
\]

映射 \(q\) 的像只落在两个纯 block
\(X_1^{\otimes n}\) 与 \(X_2^{\otimes n}\) 中，不产生 mixed words。因此

\[
\ker L=\ker L_1\oplus\ker L_2,
\]

\[
\operatorname{coker}L
\cong\operatorname{coker}L_1\oplus\operatorname{coker}L_2,
\]

而 reduced 部分正是两个 reduced 对象的 coproduct。故同构类交换幺半群满足

\[
\boxed{
\mathcal M(\mathfrak F_{m,n})
\cong
\mathcal M(\{m,nm-1\})
\times\mathbf N[D_{nm-1}]
\times\mathbf N[S_{nm}].
}
\]

这里 \(\mathcal M(\{m,nm-1\})\) 表示 reduced two-layer family 的严格
同构类幺半群。

## 7. Krull--Schmidt、ambient factor heredity 与 cancellation

two-layer support

\[
S_{\mathrm{red}}=\{m,nm-1\}
\]

是 generator-separated。事实上 \(m\) 小于任意两项和；而 \(nm-1\) 不能是
若干个 \(m\) 的和，任何已经含 \(nm-1\) 的非平凡和又严格更大。因此

\[
S_{\mathrm{red}}\cap\Sigma_{\ge2}(S_{\mathrm{red}})=\varnothing.
\]

此前的 generator-separated 定理适用于任意域：有限对偶把 differential 的
有序 Taylor components 变成有限 colored multioperator structure；
coproduct factors 对应 multioperator ideals 的直和；由所有 partial operators
和 weight projections 生成的有限作用环，配合 centroid 的 Fitting/local
论证，给出不可分解 ideal 多重集唯一。该定理还说明 factors 在完整 weighted
范畴中寻找时仍回到原 support。

所以 \(\mathcal M(\{m,nm-1\})\) 是不可分解同构类上的自由交换幺半群。第 6 节
的直积再加入独立的 disk 与 top-sphere 自由因子，推出
\(\mathcal M(\mathfrak F_{m,n})\) 也是自由交换幺半群。

还需核对 ambient factor heredity。若 \(A\in\mathfrak F_{m,n}\) 在完整
weighted 范畴中满足

\[
A\cong B*_kC,
\]

则 indecomposable quotient 可加：

\[
Q(A)\cong Q(B)\oplus Q(C).
\]

因为 \(Q(A)\) 的 support 包含于 \(\{m,nm-1,nm\}\)，\(B,C\) 的 generator
support 也都包含于同一集合。因此每个 ambient factor 自动属于
\(\mathfrak F_{m,n}\)，可应用第 5--7 节的完整分类和唯一分解。

最后，若 \(A,B,C\in\mathfrak F_{m,n}\) 且

\[
A*_kC\cong B*_kC,
\]

则两边的不可分解因子有限多重集相同。删去共同的 \(C\)-多重集即得
\(A\cong B\)。这证明定理的全部 coproduct 结论。

## 8. \(m=2\) 是真实边界，不是证明技术限制

当 \(m=2\) 时，

\[
(nm-1)+m=nm+1.
\]

所以遗漏的同权词恰好出现：

\[
T(V)_{nm+1}\supset
X\otimes Z\oplus Z\otimes X.
\]

对任意 \(n\ge2\)，取一维生成元

\[
|x|=2,\qquad |z|=2n-1,\qquad |y|=2n,
\]

并定义

\[
dx=dz=0,\qquad dy=xz.
\]

这是 square-zero differential，却不具有
\(dX=dY=0,dZ=L+q\) 的所称形式。其 \(X\otimes Z\) 分量在
\(GL(X)\times GL(Z)\times GL(Y)\) 下只作可逆变换；允许的
\(Y\mapsto RY+H(Y)\)、\(H(Y)\subset X^{\otimes n}\) 在本例中加入的项仍
closed，不能消去非零 \(xz\)。因此它不严格同构于任何 \(dY=0\) 的三层 normal
form。

在额外的角点 \((m,n)=(2,2)\)，还有

\[
m+1=nm-1=3,
\]

故 \(dX\) 可以有线性 \(X\to Z\) 项；例如

\[
dx=z,\qquad dz=dy=0.
\]

所以 \(m=2\) 需要一个真正更大的 coupled classification，不能直接复用本定理。

## 9. \(\mathbf F_2\)、\((m,n)=(3,3)\)、support \(\{3,8,9\}\) 的精确回归

有限窗口取

\[
(\dim X,\dim Z,\dim Y)\in\{0,1,2\}^3,\qquad
0<\dim X+\dim Z+\dim Y\le4.
\]

主程序枚举完整群

\[
|G|=|GL(X)|\,|GL(Z)|\,|GL(Y)|\,
2^{(\dim Y)(\dim X)^3}.
\]

它逐状态比较两种 partition：

1. 完整三角群的严格 orbit partition；
2. 由
   \(\bigl[(X,\ker L,q|_{\ker L})\bigr]\)、
   \(\operatorname{rank}L\) 与 \(\dim\operatorname{coker}L\)
   得到的 invariant partition。

两个 partition 在全部 \(66{,}374\) 个 raw states 上逐项完全相同，不只是
orbit 数目相同。

独立 verifier 不 import 主程序。它把多项式表示成 literal ordered
noncommutative words 的对称差集合；用 \(GL_2(\mathbf F_2)\) 的 swap/shear
以及每个

\[
Y_j\longmapsto Y_j+X_{i_1}X_{i_2}X_{i_3}
\]

生成完整 orbit，并对每个 raw state 直接检查 \(d^2=0\)。它又用另一种
reduced 编码：记录 \(q:\ker L\to X^{\otimes3}\) 的 nullity 及 image
subspace 的 literal \(GL(X)\)-orbit。该独立 partition 也逐状态相同。

### 精确数字

| 项目 | 数值 |
|---|---:|
| profiles | 22 |
| raw square-zero differentials | 66,374 |
| strict orbits | 2,074 |
| atomic orbits | 1,938 |
| decomposable orbits | 136 |
| block decomposition evaluations | 179 |
| atom-multiset ambiguities | 0 |
| ordered in-window coproduct evaluations | 350 |
| stabilization fibers | 350 |
| cancellation collisions | 0 |

最小三角例位于 profile \((1,1,1)\)。四个 raw differentials 是

\[
0,\qquad dz=y,\qquad dz=x^3,\qquad dz=y+x^3.
\]

它们恰有三个严格 orbit：

\[
\{0\},\qquad \{dz=y,\ dz=y+x^3\},\qquad \{dz=x^3\}.
\]

第二个 orbit 的显式三角同构是 \(y\mapsto y+x^3\)。

主数学 payload SHA-256：

26369fcce7fa259a680088fb7a9574290604fab1c413880fa183336de9f95549

独立 literal certificate SHA-256：

00b15ef110060fdf4a5cfd919b42759ecc7bca3bc73ebde7580b2231d520c130

有限零歧义与零碰撞只作越界压力回归，不参与任意域证明。

## 10. 逻辑边界与 replay

- 结论只关于 strict degree-preserving unital DG-isomorphism，不关于
  quasi-isomorphism。
- \(X,Z,Y\) 均有限维，generator weights 为正，且 \(k\) 是任意域。
- 一般三层定理的精确范围是 \(m\ge3,n\ge2\)。
- \(X^{\otimes n}\) 是有序非交换 tensor power；没有交换 words。
- 完整 automorphism 群包含全部且仅包含
  \(H:Y\to X^{\otimes n}\) 的同权三角项。
- cancellation 要求 \(A,B,C\) 位于同一个 factor-closed family。
- \(m=2\) 反例显示边界真实；本文没有分类该更大 family。
- 有限计算不推出一般定理。

~~~powershell
python -B "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.weighted_three_layer_nm\CodexAIGC.enumerate_three_layer_n3_f2.py" --check-only
python -B "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.weighted_three_layer_nm\CodexAIGC.verify_three_layer_n3_literal.py" --check-only
~~~

两条命令都应打印 PASS。
