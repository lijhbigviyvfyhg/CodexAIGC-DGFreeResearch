# Weighted tensor DG algebra 的 generator-separated 与三层 Krull--Schmidt 定理

## 0. 范围、主结论与等级

固定任意域 \(k\)。对象是有限正分次生成空间上的 connected cochain
associative tensor DG algebra

\[
A=(T(V),d),\qquad
V=\bigoplus_{n>0}V_n,\qquad
|d|=1.
\]

同构始终指保持单位、内部次数和 differential 的严格 DG 代数同构；coproduct
是在 \(k\) 上 amalgamated 的 free product。

本报告给出两个不依赖有限枚举的任意域定理。

> **定理 A（generator-separated support）。** 令
> \(S\subset\mathbf Z_{>0}\) 为有限集合，并设
> \[
> S\cap\Sigma_{\ge2}(S)=\varnothing,\qquad
> \Sigma_{\ge2}(S)
> =\{s_1+\cdots+s_r:r\ge2,\ s_i\in S\}.
> \]
> 则对 generator support 包含于 \(S\) 的每个 weighted tensor DG algebra，
> 即使先在整个 weighted 范畴中寻找 coproduct 分解，所有因子也自动回落到该
> family，且不可分解因子多重集唯一。进一步，若 \(A,B,C\) 的 support 都包含于
> \(S\)，则 \(A*_kC\cong B*_kC\) 蕴含 \(A\cong B\)。

> **定理 B（完整三层 family）。** 对每个 \(m\ge3\)，generator support
> 包含于
> \[
> S_m^{(3)}=\{m,2m-1,2m\}
> \]
> 的每个 weighted tensor DG algebra 同样具有上述 ambient factor
> heredity 与唯一分解。进一步，若 \(A,B,C\) 都属于该三层 family，则
> \(A*_kC\cong B*_kC\) 蕴含 \(A\cong B\)。

定理 A 严格弱化了此前的 linear-separated 条件

\[
\bigl(S\cup(S+1)\bigr)\cap\Sigma_{\ge2}(S)=\varnothing.
\]

特别地，每个完整区间

\[
\boxed{[m,2m-1]\cap\mathbf Z\qquad(m\ge2)}
\]

都满足定理 A，并包含不可线性化对象

\[
N_m=\bigl(T(x,z),d\bigr),\qquad
|x|=m,\quad |z|=2m-1,\quad dx=0,\quad dz=x^2.
\]

定理 B 又加入了 weight \(2m\)；该处 generator 本身与 decomposable word
\(x^2\) 同权，完整自同构群含真正的 nonlinear triangular 部分。第 9 节的
\(\mathbf F_2\) 计算完整纳入这些三角自同构，但只作回归证书，不参与任意域证明。

## 1. Generator-separated 条件消除 map 的三角项

称有限 support \(S\) **generator-separated**，若

\[
S\cap\Sigma_{\ge2}(S)=\varnothing.
\]

### 引理 1.1

设 \(V,W\) 的 support 都包含于 generator-separated 集合 \(S\)。对每个
\(s\in S\)，有

\[
T(W)_s=W_s.
\]

因此每个保持次数与单位的代数 map \(F:T(V)\to T(W)\) 满足

\[
F(V_s)\subseteq W_s.
\]

特别地，完整分次自同构群就是
\(\prod_{s\in S}GL(V_s)\)，没有遗漏 nonlinear triangular automorphism。

#### 证明

次数 \(s\) 的长度至少二的自由词，其字母权重和属于
\(\Sigma_{\ge2}(S)\)，不可能等于 \(s\in S\)。正次数生成元也不可能映到标量，
所以 \(T(W)_s\) 只有长度一部分 \(W_s\)。证毕。

这个引理不约束 \(T(V)_{s+1}\)。若
\(s+1\in\Sigma_{\ge2}(S)\)，则 \(d(V_s)\) 仍可含 nonlinear words。

## 2. Differential 的 finite colored multioperator dual

对每个 \(s\in S\) 和每个有序权重串

\[
\alpha=(s;t_1,\ldots,t_r),\qquad
r\ge1,\quad t_i\in S,\quad
t_1+\cdots+t_r=s+1,
\]

令

\[
\Delta_\alpha:V_s\longrightarrow
V_{t_1}\otimes\cdots\otimes V_{t_r}
\]

为 \(d|_{V_s}\) 的相应自由词坐标。这里 \(r=1\) 包含 linear differential；
所有 operations 的 arity 都至少为一，没有 nullary operation。由于 \(S\) 有限且
权重为正，只出现有限多个 \(\alpha\)。

令 \(E_s=V_s^\vee\)、\(E=\bigoplus_sE_s\)，逐坐标定义

\[
\mu_\alpha:E_{t_1}\otimes\cdots\otimes E_{t_r}
\longrightarrow E_s
\]

满足

\[
\left\langle\mu_\alpha(e_1,\ldots,e_r),v\right\rangle
=
\left\langle e_1\otimes\cdots\otimes e_r,\Delta_\alpha(v)\right\rangle.
\]

右边按显示的有序 tensor slots 配对，不交换因子。若采用另一套 graded-dual
Koszul 约定，只会按固定 color pattern 同时乘一个符号，不改变 ideal、直和或
同构判定。

由引理 1.1，严格 DG 同构的生成元部分是线性的。对它取 inverse dual 后，DG
交换式恰好等价于保持全部 \(\mu_\alpha\) 和 weight colors。因此固定 \(S\) 的严格
DG 同构 groupoid 与这些 finite colored multioperator structures 的同构 groupoid
对应；其中只取满足由 \(d^2=0\) 诱导的二次 identities 的结构。

## 3. Coproduct 与 multioperator ideal 直和

称 graded subspace \(I\subseteq E\) 为 multioperator ideal，若对每个
\(\mu_\alpha\)，只要任一输入属于 \(I\)，其余输入任意，输出就属于 \(I\)。

若 \(E=I\oplus J\) 是两个 multioperator ideals 的向量空间直和，则任何同时含
\(I\)-输入与 \(J\)-输入的 operation 值同时属于 \(I\) 与 \(J\)，故为零；全部
输入来自同一因子时，输出仍在该因子。所以 operations 严格 block diagonal。

反之，若

\[
(T(V),d)\cong
(T(V^{(1)}),d_1)*_k(T(V^{(2)}),d_2),
\]

则 generator space 和所有 Taylor components 都是 block sum；有限对偶给出
\(E=E^{(1)}\oplus E^{(2)}\) 的 ideal 直和。对 ideal 直和取有限对偶则恢复
block differential，因而恢复 free product。

square-zero 条件没有丢失：总 differential 已满足 \(d^2=0\)，block restriction
的平方就是总平方在该生成子空间上的限制；反向两个 square-zero blocks 的
free product 也平方为零。

## 4. Partial-operator ring、weight projections 与 ideals

对每个 operation \(\mu=\mu_\alpha\)、每个输入槽 \(i\)，以及其他槽中任意固定
齐次输入 \(\mathbf a\)，定义 partial multiplication operator

\[
L_{\mu,i,\mathbf a}:E\longrightarrow E.
\]

它在匹配第 \(i\) 个 input color 的部分按

\[
x\longmapsto
\mu(a_1,\ldots,a_{i-1},x,a_{i+1},\ldots,a_r)
\]

作用，在其他 weight colors 上为零。令

\[
R\subseteq\operatorname{End}_k(E)
\]

为由单位、全部 \(L_{\mu,i,\mathbf a}\) 与所有 weight projections
\(e_s:E\to E_s\) 生成的结合子代数。加入 \(e_s\) 是必要的；否则
\(R\)-submodule 未必 graded。

### 引理 4.1

\[
\boxed{
R\text{-submodules of }E
=
\text{graded multioperator ideals of }E.
}
\]

#### 证明

multioperator ideal 对所有 partial operators 稳定，graded 条件又给出对所有
\(e_s\) 的稳定性，故它是 \(R\)-submodule。反向，\(R\)-submodule 对 \(e_s\)
稳定，因而分次；再逐槽使用所有 partial operators，恰好得到 ideal 条件。证毕。

## 5. WRKS 的 canonical-projection 交换步骤

普通 \(R\)-module 同构未必保持多元 operations，所以不能只引用 module
Krull--Schmidt 后把 module-isomorphic summands 当成 DG factors。

对 multioperator structure \(M\)，定义 graded centroid

\[
\mathcal C(M)=\operatorname{End}_R(M).
\]

等价地，\(c\in\mathcal C(M)\) 保持 weights，且对每个 operation 和每个 slot，

\[
c\,\mu(x_1,\ldots,x_r)
=
\mu(x_1,\ldots,cx_i,\ldots,x_r).
\]

### 引理 5.1：不可分解 ideal 的 centroid 是 local

若非零 ideal \(I\) 不能写成两个非零 ideals 的直和，则
\(\mathcal C(I)\) 是 local ring。

#### 证明

\(I\) 是 finite-length \(R\)-module。对任意
\(c\in\mathcal C(I)\)，Fitting lemma 给出充分大 \(N\) 下的直和

\[
I=\ker(c^N)\oplus\operatorname{im}(c^N).
\]

两项是 \(R\)-submodules，故由引理 4.1 是 graded multioperator ideals。
不可分解性迫使其中一项为零，所以 \(c\) 或者可逆，或者 nilpotent。若 \(c\)
不可逆，则 \(1-c\) 可逆；这是 \(\mathcal C(I)\) 为 local ring 的判据。证毕。

### 引理 5.2：匹配由真正的 operation-isomorphism 给出

设

\[
E=I_1\oplus\cdots\oplus I_r
=J_1\oplus\cdots\oplus J_s
\]

是两套不可分解 graded multioperator ideals 分解。固定 \(I=I_i\)，分别记
\(p_I,p_{J_j}\) 为两套 ideal 直和的 canonical projections。则某个 \(j\) 使

\[
p_{J_j}|_I:I\longrightarrow J_j
\]

成为 multioperator isomorphism。

#### 证明

mixed operations 为零，所以每个 canonical projection 既是 centroid element，
又满足

\[
p_I\mu(x_1,\ldots,x_r)
=\mu(p_Ix_1,\ldots,p_Ix_r);
\]

因此它是全部 operations 的 homomorphism。令

\[
a_j=p_Ip_{J_j}|_I\in\mathcal C(I).
\]

由 \(\sum_jp_{J_j}=1_E\) 得 \(\sum_ja_j=1_I\)。引理 5.1 说明
\(\mathcal C(I)\) 是 local；不可逆元构成唯一极大理想，所以某个 \(a_j\) 可逆。

写

\[
f=p_{J_j}|_I:I\to J_j,\qquad
g=p_I|_{J_j}:J_j\to I,\qquad
gf=a_j.
\]

则

\[
e=f(gf)^{-1}g\in\mathcal C(J_j)
\]

是非零 idempotent。\(J_j\) 不可分解，故同一 Fitting 论证迫使
\(e=1_{J_j}\)。于是 \(f,g\) 均为线性双射。由于 \(f\) 是 canonical projection
的限制，它保持全部 operations；双射 operation homomorphism 的逆也保持
operations。因此 \(f\) 是真正的 multioperator isomorphism，而不只是抽象
\(R\)-module 同构。证毕。

用该匹配交换 \(I_i\) 与 \(J_j\)，再对余下直和或相应 quotient 归纳，得到
\(r=s\)，并在重排后逐项得到 operation-isomorphisms。有限维性保证反复拆分
终止，所以因子存在且同构类多重集唯一。

## 6. 定理 A 与 ambient factor heredity

第 2--5 节证明 fixed-\(S\) 子范畴内的 Krull--Schmidt。若 \(A\) 的 support
包含于 \(S\)，并且在整个 weighted 范畴中

\[
A\cong B*_kC,
\]

则 indecomposable quotient 的可加性给出

\[
Q(A)\cong Q(B)\oplus Q(C)
\]

作为 graded vector spaces；所以 \(B,C\) 的 support 都包含于 \(S\)。
generator-separated 条件对 subsets 遗传，引理 1.1 说明这次 ambient
factorization 仍是 multioperator ideal 直和。故 ambient 中没有额外因子。

于是 family 对象即使允许在完整 weighted 范畴中寻找分解，其原子因子多重集
仍唯一。cancellation 的量词另行固定：若 \(A,B,C\) 的 support 都包含于 \(S\)，
并且

\[
A*_kC\cong B*_kC,
\]

比较两边唯一原子多重集并删去 \(C\) 的有限多重集，得到 \(A\cong B\)。
这里的 ambient 只修饰单个 family 对象的 factorization 搜索范围；它不声称可
消去一个 support 位于 \(S\) 外的任意公共因子 \(C\)。这证明定理 A。

## 7. 严格扩大的完整区间族

令 \(S_m=[m,2m-1]\cap\mathbf Z\)，其中 \(m\ge2\)。长度至少二的词权重至少
为 \(2m\)，而 \(S_m\) 的最大元是 \(2m-1\)，故

\[
S_m\cap\Sigma_{\ge2}(S_m)=\varnothing.
\]

旧条件确实失败，因为

\[
2m\in S_m+1,\qquad
2m=m+m\in\Sigma_{\ge2}(S_m).
\]

\(N_m\) 的 differential \(dz=x^2\) 是非线性的，而且不可线性化。其
indecomposable quotient differential 为零；若它严格 DG 同构于纯线性对象，
目标的线性 differential 也只能为零。链映射等式与同构的单射性随后推出
\(d=0\)，与 \(dz=x^2\ne0\) 矛盾。

故定理 A 真正加入了无限多个 nonlinear、不可线性化对象及其全部 ambient
coproduct factors。

## 8. 完整三层 family 的任意域归约与定理 B

固定 \(m\ge3\)，并写

\[
X=V_m,\qquad Z=V_{2m-1},\qquad Y=V_{2m}.
\]

权重直接给出每个 differential 的唯一形式

\[
dX=dY=0,\qquad
dZ=L(Z)+q(Z),
\]

其中

\[
L:Z\to Y,\qquad q:Z\to X\otimes X.
\]

这些 differential 全部自动平方为零。完整分次代数自同构唯一形如

\[
X\mapsto PX,\qquad
Z\mapsto QZ,\qquad
Y\mapsto RY+H(Y),
\]

其中

\[
P\in GL(X),\quad Q\in GL(Z),\quad R\in GL(Y),\quad
H\in\operatorname{Hom}(Y,X\otimes X).
\]

这里已经包含全部 nonlinear triangular terms：weight \(2m\) 的 decomposable
words 只有 \(X\otimes X\)，而 weights \(m\) 与 \(2m-1\) 没有同权
decomposable words。

### 8.1 完整群作用与 reduced invariant

在共轭作用下，

\[
L'=RLQ^{-1},\qquad
q'=(P\otimes P)qQ^{-1}+HLQ^{-1}.
\]

令

\[
K=\ker L,\qquad C=\operatorname{coker}L,\qquad
\bar q=q|_K:K\to X\otimes X.
\]

因为 \(HL|_K=0\)，任意完整三角同构都把 \(K\) 送到 \(K'\)，并在 \(K\) 上满足

\[
\bar q'\,Q|_K=(P\otimes P)\bar q.
\]

所以以下三项是严格同构不变量：

\[
\boxed{
\bigl[(X,K,\bar q)\bigr],\qquad
r=\operatorname{rank}L,\qquad
c=\dim\operatorname{coker}L.
}
\]

第一项正是 support \(\{m,2m-1\}\) 的 two-colored nonlinear DG 对象，已由
定理 A 控制。

### 8.2 三角消元与分类的充分性

任选向量空间分裂

\[
Z=K\oplus U,\qquad
Y=L(U)\oplus C,
\]

其中 \(L|_U:U\to L(U)\) 是同构。定义

\[
H(Lu)=-q(u)\quad(u\in U),\qquad H(C)=0.
\]

三角换元 \(Y\mapsto Y+H(Y)\) 杀掉 \(q|_U\)，但不改变
\(\bar q=q|_K\)。因此得到严格 DG 同构

\[
\boxed{
A\cong
M(X,K,\bar q)
*_k D_{2m-1}^{\,r}
*_k S_{2m}^{\,c}.
}
\]

其中

\[
M(X,K,\bar q)=
\bigl(T(X\oplus K),d\bigr),\qquad
dX=0,\quad dk=\bar q(k),
\]

\(D_{2m-1}\) 是一对 generators \(z_{2m-1},y_{2m}\) 且 \(dz=y\) 的 disk，
\(S_{2m}\) 是 degree \(2m\) 的 sphere。

反过来，只要两个对象的
\(\bigl[(X,K,\bar q)\bigr]\)、\(r\)、\(c\) 相同，就先把各自 \(L\) 分裂并作上述
三角消元，再用 reduced strict isomorphism、disk bases 和 coker bases 拼出
严格 DG 同构。因此这三项是完整分类，不只是必要不变量。

这也排除了 stabilizer mixing 漏洞。保持 \(L\) 的 \(Q,R\) 可以改变所选补空间
\(U,C\)，但 \(K=\ker L\)、\(\operatorname{coker}L\) 是内在对象；任意
\(H\)-项在 \(K\) 上消失。补空间上的 \(q\) 正是可被 \(H\) 消掉的 gauge 数据，
不会改变 reduced isoclass。

### 8.3 Coproduct 相容、唯一分解与 ambient heredity

对 block coproduct，

\[
\ker(L_1\oplus L_2)=\ker L_1\oplus\ker L_2,
\]

\[
\operatorname{coker}(L_1\oplus L_2)
\cong\operatorname{coker}L_1\oplus\operatorname{coker}L_2,
\]

且 reduced tensor 是 \(\bar q_1\oplus\bar q_2\)。所以严格同构类幺半群有自然
同构

\[
\boxed{
\mathcal M\bigl(S_m^{(3)}\bigr)
\cong
\mathcal M\bigl(\{m,2m-1\}\bigr)
\times\mathbf N[D_{2m-1}]
\times\mathbf N[S_{2m}].
}
\]

第一个因子由定理 A 是自由交换幺半群，后两个因子显然也是；故三层 family 的
同构类幺半群自由，并在三个 operands 都属于该 family 时具有 cancellation。

最后，若一个三层对象在整个 weighted 范畴中分解，profile 可加性迫使每个因子
的 support 仍包含于 \(\{m,2m-1,2m\}\)。上述完整分类适用于每个因子，故没有
逃出三层范畴的额外分解。这证明定理 B 的 ambient factor heredity 与唯一分解。
同样，ambient 不把 cancellation 扩大到任意 outside-support 公共因子。

## 9. \(\mathbf F_2\) 上 \(\{3,5,6\}\) 的越界压力回归

这里 \(m=3\)。相对于定理 A，weight \(6=3+3\) 越过
generator-separated 边界；相对于定理 B，它是首个具体三层窗口。有限计算只作
独立回归，不是定理 B 的证明。

窗口取每个 profile

\[
(\dim X,\dim Z,\dim Y)\in\{0,1,2\}^3,\qquad
0<\dim X+\dim Z+\dim Y\le5.
\]

主程序对每个 orbit 使用完整群

\[
|G|
=|GL(X)|\,|GL(Z)|\,|GL(Y)|
2^{(\dim Y)(\dim X)^2}.
\]

独立 verifier 不 import 主程序，改用 literal noncommutative words、
\(GL_2\) 的 swap/shear 与每个
\(Y_j\mapsto Y_j+X_uX_v\) 三角平移生成完整轨道。

最小显式三角 DG 同构为

\[
\begin{aligned}
A_0:&\quad dz=y,\\
A_1:&\quad dz=y+x^2,
\end{aligned}
\qquad
|x|=3,\quad |z|=5,\quad |y|=6,
\]

其中

\[
F(x)=x,\qquad F(z)=z,\qquad F(y)=y+x^2
\]

给出 \(A_0\cong A_1\)，并且

\[
A_0\cong T(x,0)*_kT(z,y;dz=y).
\]

另一个边界类

\[
A_2:\qquad dz=x^2,\qquad dy=0
\]

满足

\[
A_2\cong T(x,z;dz=x^2)*_kT(y,0).
\]

\(A_2\) 与 \(A_0,A_1\) 不同构，因为前者的 \(d_Q\) 秩为零，后两者的
\(d_Q\) 秩为一。这三个类正是 profile \((1,1,1)\) 的全部严格轨道。

### 精确有限数字

| 项目 | 数值 |
|---|---:|
| profiles | 25 |
| raw square-zero differentials | 1,526 |
| strict orbits under complete triangular groups | 96 |
| decomposable orbits | 78 |
| atom-multiset ambiguities | 0 |
| stabilization maps | 241 |
| source-class evaluations | 368 |
| cancellation collisions | 0 |

主数学 payload SHA-256：

`656175b0c599650d752d165bef110218072fca118806765a891fb2ecbdb647e2`

独立 literal-word certificate SHA-256：

`baeade54fa2b4ab13792aadc1f9ecaecd11d94e6cccc29f0df5ceb79d8a0c379`

## 10. 逻辑边界与 replay

- 所有结论只关于 strict degree-preserving unital DG-isomorphism，不关于
  quasi-isomorphism。
- 定理 A 要求 finite positive support 与有限维 generator space。
- 定理 A 允许 nonlinear differential，但完整 triangular normal form 在其范围
  内确实退化为线性 generator maps。
- 定理 B 专门处理 \(\{m,2m-1,2m\}\)、\(m\ge3\)；不声称任意包含
  decomposable generator weight 的 support 都有 cancellation。
- 两个定理中的 cancellation 都要求 \(A,B,C\) 属于相应 factor-closed support
  family；ambient 只表示 family 对象的分解可先在完整 weighted 范畴中寻找。
- multioperator operations 全部 arity 至少一；weight projections 已加入
  partial-operator ring。
- WRKS 匹配使用 canonical projection restrictions 与 centroid idempotent；没有
  把任意 module isomorphism 冒充 factor isomorphism。
- \(d^2=0\) identities 随 block restriction 继承。
- 有限 \(\mathbf F_2\) 的零碰撞不用于证明任意域定理。

~~~powershell
python -B "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.weighted_cancellation_frontier2\CodexAIGC.enumerate_frontier2.py" --check-only
python -B "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.weighted_cancellation_frontier2\CodexAIGC.verify_frontier2_literal.py" --check-only
~~~

两条命令都应打印 `PASS`。完整逐 profile 轨道、分解与 241 个稳定化映射在
`CodexAIGC.frontier2_results.json`；独立核验摘要在
`CodexAIGC.frontier2_literal_certificate.json`。
