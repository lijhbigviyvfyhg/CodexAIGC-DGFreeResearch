# Q005 的可证边界：rank-zero 线性 rigidification、完整 DG gerbe 与射影半稳定层

## 0. 对象、作用与结论等级

设 \(k\) 为任意域，\(V\) 为二维 \(k\)-向量空间，并令

\[
X=\Gamma^3(V)=(V^{\otimes3})^{S_3},\qquad
H=\operatorname{GL}(V).
\]

有效 twisted 作用为

\[
\rho(h)T=\det(h)^{-1}h^{\otimes3}T.
\]

本文件严格区分三个群。

1. \(H\) 是有效的 twisted 线性群。
2. \(G_0=\operatorname{GL}(V)\times\mathbb G_m\) 是忽略二次平移后的
   **translation-rigidified 线性群**，其作用为

   \[
   (P,s)\cdot T=sP^{\otimes3}T.
   \]
3. profile \((1,1,2)\) 的完整 graded DG automorphism group 是

   \[
   \widetilde G=W\rtimes G_0,
   \qquad W=(V^{\otimes2},+)\simeq\mathbb G_a^4.
   \]

若把 degree-two generator 写为 \(z\)，则 \(W\) 来自
\(z\mapsto z+h\)，\(h\in V^{\otimes2}\)。在 zero-product rank-zero 层
\(d(V)=0\)、\(d(z)=T\in\Gamma^3(V)\) 中，\(d(h)=0\)，所以 \(W\) 对
\(X\) 平凡作用，但它仍是完整 quotient stack 的 inertia，不能从栈中删除。

本包的结论分为两层。

| 对象 | 结论 | 状态 |
|---|---|---|
| \([X/H]\) | \(k[X]^H=k\)；特征零 good，正特征非 good；任意特征 adequate | 已证 |
| \([X/G_0]\) | \([X/H]\times B\mathbb G_m\)；与上一行有相同 good/adequate 边界 | 已证，translation-rigidified |
| \([X/\widetilde G]\) | 到 \([X/H]\) 的相对 \(BN\)-gerbe；任意特征均非 good、非 adequate | 已证，完整 DG 栈 |
| 三者的 strict orbit / affine invariant ring | 相同；全仿射 categorical quotient 都是一点 | 已证 |
| coarse moduli | 三者均无 locally separated coarse moduli space | 已证；不排除任意怪异 non-locally-separated target |
| 去零后的有效线性栈 | \([X^\times/H]\simeq[\mathbf P(X)/\operatorname{PGL}_2]\) | 已证 |
| 射影 GIT | quotient 为一点；semistable rigidified stack 仍保留 stabilizer/torsor 数据 | 已证，含特征 \(2,3\) |

这里必须区分 strict \(H(k)\)-轨道集合、quotient stack、good/adequate
moduli space 与 coarse moduli space。它们在本例中绝不等价。

## 1. 线性群的 split ineffective kernel

定义

\[
\Phi:G_0\longrightarrow H,
\qquad
\Phi(P,s)=s\det(P)P.
\]

映射

\[
\sigma:H\longrightarrow G_0,
\qquad
M\longmapsto(M,\det(M)^{-1})
\]

给出分裂，且

\[
K:=\ker\Phi
=\{(tI_2,t^{-3}):t\in\mathbb G_m\}
\simeq\mathbb G_m.
\]

在线性群 \(G_0\) 内，\(K\) 是中心子群并在 \(X\) 上平凡作用。因此

\[
\boxed{[X/G_0]\simeq[X/H]\times BK.}
\]

这条直积分解只适用于 \(G_0\)，不能直接提升到完整群
\(\widetilde G\)。

## 2. 完整 DG 群与相对 \(BN\)-gerbe

把 degree-two generator 的线性缩放写作 \(z\mapsto\gamma z\)，并令
\(s=\gamma^{-1}\)。共轭给出 \(G_0\) 在 \(W\) 上的作用

\[
(P,s)\cdot h=sP^{\otimes2}h.
\]

特别地，\((tI_2,t^{-3})\in K\) 在 \(W\) 上以权 \(t^{-1}\) 作用。因此
\(K\) 在 \(\widetilde G\) 中不中心。令

\[
N=W\rtimes K.
\]

把 \(\Phi\) 扩张为 \(\widetilde G\to H\)，并令 \(W\) 映到恒等元，则得到
split exact sequence

\[
1\longrightarrow N\longrightarrow\widetilde G
\longrightarrow H\longrightarrow1,
\qquad
\widetilde G\simeq N\rtimes H.
\]

\(N\) 全部平凡作用于 \(X\)，但 \(H\) 对 \(N\) 的共轭作用非平凡。因此

\[
\boxed{[X/\widetilde G]\longrightarrow[X/H]}
\]

是相对 \(BN\)-gerbe，而一般不是直积。每个 \(T\in X\) 的完整稳定子满足

\[
1\longrightarrow N\longrightarrow
\underline{\operatorname{Stab}}_{\widetilde G}(T)
\longrightarrow\underline{\operatorname{Stab}}_H(T)
\longrightarrow1,
\]

并由所选 section 分裂为半直积。

### 定理 2.1（完整 DG 栈从不 good 或 adequate）

对任意域 \(k\)，

\[
[X/\widetilde G]\longrightarrow\operatorname{Spec}k
\]

既不是 good moduli morphism，也不是 adequate moduli morphism。

#### 证明

零向量给出 \(\widetilde G\)-等变 retraction
\(X\to\{0\}\to X\)。若上式 cohomologically affine，把任意
\(\widetilde G\)-模满射张量为 \(k[X]\)-模并在零点取值，即推出
\(\widetilde G\)-invariants 正合，所以 \(\widetilde G\) linearly reductive。
若上式 adequate，同一 retraction 与 power-lifting 论证推出
\(\widetilde G\) geometrically reductive。

可是 \(\widetilde G\) 是 smooth connected affine group，且含正规
unipotent radical \(W\simeq\mathbb G_a^4\)，所以其 identity component
不是 reductive。Alper, Theorem 9.7.6 因而排除 geometric reductivity，
更排除 linear reductivity。证毕。

同理，完整 DG semistable stack 的每个 stabilizer 中，\(W\) 都是正规
unipotent 子群。其 geometric reduced identity component 含
\(W\rtimes K\)，因而不是 reductive，所以 stabilizer 不可能 linearly
reductive，完整 semistable stack 从不 good。

它也从不 adequate。特征不等于 \(3\) 时完整 stabilizer 是 smooth，直接由
Alper, Theorem 9.7.6 排除 geometric reductivity。特征 \(3\) 时，在
\(\bar k\) 上令 \(Q\) 为完整 stabilizer、\(Q_{\mathrm{red}}\) 为其 reduced
subgroup；商 \(Q/Q_{\mathrm{red}}\) 是 finite，因而 affine。若 \(Q\)
geometrically reductive，Alper, Theorem 9.4.1 会推出
\(Q_{\mathrm{red}}\) geometrically reductive。但
\((Q_{\mathrm{red}})^0\) 是含正规 unipotent radical \(W\) 的 smooth
nonreductive 群，与 Theorem 9.7.6 矛盾。

## 3. 全仿射线性不变量环只有常数

### 定理 3.1

对任意域 \(k\)，

\[
\boxed{k[X]^H=k.}
\]

#### 证明

中心标量 \(tI_2\in H\) 满足

\[
\rho(tI_2)T=(t^2)^{-1}t^3T=tT.
\]

令

\[
R=k[X]=\operatorname{Sym}(X^\vee)
=\bigoplus_{d\ge0}R_d.
\]

中心群概形 \(C=\mathbb G_m\) 在 \(R_d\) 上的 coaction 是

\[
f\longmapsto f\otimes t^{-d}.
\]

若 \(f=\sum_df_d\) 在 \(H\) 下不变，则也在 \(C\) 下不变。Laurent
单项式 \(t^{-d}\) 在 \(k[t,t^{-1}]\) 中 \(k\)-线性无关，故所有
\(d>0\) 的 \(f_d\) 均为零。因此 \(f\in k\)。这是 group-scheme comodule
证明，不依赖 \(k^\times\) 的点数，所以适用于有限域及特征 \(2,3\)。

由于 \(W\) 与 \(K\) 都平凡作用于参数，而 \(G_0\to H\) 忠实平坦满射，

\[
k[X]^{G_0}=k[X]^{\widetilde G}=k[X]^H=k.
\]

三种仿射 categorical quotient 都是 \(\operatorname{Spec}k\)。这句只涉及
invariant ring；它不把完整 DG 栈错误地变成 adequate quotient。

## 4. rigidified 线性栈的 good 与 adequate 边界

### 定理 4.1

\[
[X/H]\longrightarrow\operatorname{Spec}k
\begin{cases}
\text{是 good moduli},&\operatorname{char}k=0,\\
\text{不是 good moduli},&\operatorname{char}k>0,
\end{cases}
\]

而在任意特征它都是 adequate moduli morphism。相同结论适用于
\([X/G_0]\simeq[X/H]\times B\mathbb G_m\)。

#### 证明

特征零时 \(\operatorname{GL}_2\) linearly reductive；Alper,
Theorem 13.2 给出 affine good quotient。

正特征下，若 \([X/H]\to\operatorname{Spec}k\) cohomologically affine，
利用零点 retraction，可从 \(R\otimes M\twoheadrightarrow R\otimes N\)
的不变量正合性在零点取值，推出任意 \(H\)-模满射的 invariants 仍满射。
于是 \(H\) linearly reductive。Nagata 的分类说明正特征 linearly
reductive algebraic group 的 connected identity component 必须是 torus；
\(\operatorname{GL}_2\) 不满足。Alper adequate v3 §9.1 在
Theorem 9.1.4 前也明确记录了这一分类边界。

任意特征下，\(\operatorname{GL}_2\) 是 reductive group。Alper,
Theorem 9.7.6 给出 geometric reductivity，Theorem 9.1.4 给出

\[
[X/H]\longrightarrow\operatorname{Spec}k[X]^H
=\operatorname{Spec}k
\]

为 adequate moduli morphism。\(G_0\) 也是 reductive，故同理。

## 5. closure-equivalence 与 locally separated coarse 边界

对任意几何点 \(T\in X(\bar k)\)，一参数子群
\(\lambda(t)=tI_2\) 满足 \(\lambda(t)T=tT\)，并在 \(t=0\) 退化到零。因此

\[
0\in\overline{H\cdot T}.
\]

Alper, adequate-moduli Theorem 5.3.1 说明 adequate quotient 恰识别轨道
闭包相交的几何点，所以 rigidified adequate quotient 把所有点送到一点。
这不抹去 strict orbit 分类。

### 定理 5.1

\([X/H]\)、\([X/G_0]\) 与完整 DG 栈 \([X/\widetilde G]\) 都不存在
locally separated algebraic space 作为 coarse moduli space。

#### 证明

对前两个栈，adequate morphism 到一点对 locally separated algebraic
spaces 的映射具有 universal property（Alper, Theorem 7.2.1）。若 coarse
map \(c\) 的目标 locally separated，则 \(c\) 必经一点分解，因而在每个
代数闭扩域的几何点上为常值。但零 tensor 与任一非零 tensor 不是同构对象，
违反 coarse moduli 对几何同构类的双射要求。

完整 DG 栈到 \([X/H]\) 是 gerbe。到 algebraic space 的 morphism 在 gerbe
cover 上唯一下降到 \([X/H]\)，随后仍由上述 universality 经一点分解，故
同样矛盾。

这里没有外推到任意 non-locally-separated algebraic-space target。

## 6. 去零、射影化与 linearization

令 \(X^\times=X\setminus\{0\}\)。中心
\(C=\mathbb G_m\subset H\) 以普通尺度自由作用，且

\[
X^\times/C=\mathbf P(X),\qquad
H/C=\operatorname{PGL}(V).
\]

因此

\[
\boxed{[X^\times/H]\simeq
[\mathbf P(X)/\operatorname{PGL}_2].}
\]

translation-rigidified 线性栈满足

\[
[X^\times/G_0]\simeq
[\mathbf P(X)/\operatorname{PGL}_2]\times B\mathbb G_m,
\]

而完整 DG 栈仍是到有效射影栈的相对 \(BN\)-gerbe。

由于三次表示在 \(\operatorname{SL}_2\to\operatorname{PGL}_2\) 的中心上
可能带非平凡字符，统一安全的 GIT linearization 是可下降的
\(\mathcal O_{\mathbf P(X)}(2)\)。使用相应 Veronese 不改变 \(\operatorname{Proj}\)。

## 7. 小特征射影不变量

取坐标

\[
T=(A,B,C,D)
=Ae_{000}+B(e_{001}+e_{010}+e_{100})
+C(e_{011}+e_{101}+e_{110})+De_{111}.
\]

### 7.1 特征不为 \(2,3\)

\[
k[X]^{\operatorname{SL}_2}=k[\Delta],\qquad \deg\Delta=4,
\]

其中在 divided coordinates 中可取

\[
\Delta=
3B^2C^2+6ABCD-4B^3D-4AC^3-A^2D^2.
\]

semistable locus 是 \(\Delta\ne0\)，即三个几何根互异。

### 7.2 特征二

\(\Gamma^3(V)\to\operatorname{Sym}^3(V)\) 仍为同构，但 discriminant
成为平方：

\[
\boxed{
J=AD+BC,\qquad
k[X]^{\operatorname{SL}_2}=k[J],\qquad
\Delta=J^2.}
\]

对 twisted \(H\)-作用，

\[
J(h\star T)=\det(h)J(T).
\]

因此 reduced singular hypersurface 是 \(J=0\)，而经典 discriminant
scheme 是其双重结构。semistable locus 是 \(J\ne0\)。

### 7.3 特征三

此时 \(\Gamma^3(V)\to\operatorname{Sym}^3(V)\) 只保留 \((A,D)\)。正确的
相对不变量是

\[
\boxed{
F=AC^3+B^3D+A^2D^2,
\qquad k[X]^{\operatorname{SL}_2}=k[F].}
\]

符号代入给出

\[
F(h\star T)=\det(h)^2F(T).
\]

因此 semistable locus 是 \(F\ne0\)。在代数闭域上，非零射影轨道有

\[
m=(0,1,0,0),\quad
r_0=(1,0,0,0),\quad
r_1=(1,1,0,0),\quad
r_*=(1,0,1,0),
\]

前三个位于 \(F=0\) 的 nullcone，\(r_*\) 是唯一 semistable 几何轨道。

## 8. 全次数 invariant-ring 证明

以下论证在代数闭包 \(\bar k\) 上进行，再下降到 \(k\)。令
\(R=\bar k[A,B,C,D]\)，并在特征二取 \(I=J\)，特征三取 \(I=F\)。

### 8.1 从 twisted \(GL_2\) 轨道调整到固定 fiber 的 \(SL_2\) 轨道

既有 rank-zero 几何轨道分类说明 \(I\ne0\) 是单一 twisted-\(GL_2\)
几何轨道。

- 特征二中 \(I(h\star T)=\det(h)I(T)\)。若两个 tensor 有相同非零
  \(I\)-值，则 transporter 自动满足 \(\det(h)=1\)。
- 特征三中 \(I(h\star T)=\det(h)^2I(T)\)，故同 fiber transporter 有
  \(\det(h)=\pm1\)。若 determinant 为 \(-1\)，则在源 tensor 的
  stabilizer 中复合 determinant 为 \(-1\) 的 reduced \(\mu_2\)-点，便得到
  determinant \(1\) 的 transporter。

因此每个非零 \(I\)-fiber 是单一 \(SL_2\)-轨道。特征不为 \(2,3\) 时对
\(\Delta\) 作同样 determinant 调整。

### 8.2 不变有理函数域

非零 generic fiber 是 homogeneous \(SL_2\)-space，因而其函数域中没有
非常数 invariant。于是

\[
\bar k(X)^{\operatorname{SL}_2}=\bar k(I).
\]

这一步使用的是 generic homogeneous fiber，而不是有限域点数或低次数枚举。

### 8.3 从有理函数域回到整环

包含 \(\bar k[I]\hookrightarrow R\) 使 \(R\) 成为 torsion-free
\(\bar k[I]\)-module；因为 \(\bar k[I]\) 是 PID，所以 \(R\) flat。每个
\(I-c\) 都是非单位，故所有 fiber 非空，因而该扩张 faithful flat。
于是任意 ideal \(\mathfrak a\subset\bar k[I]\) 满足

\[
\mathfrak aR\cap\bar k[I]=\mathfrak a.
\]

若 \(p(I)/q(I)\in R\) 且 \(p,q\) 互素，则
\(p(I)\in q(I)R\cap\bar k[I]=q(I)\bar k[I]\)，迫使 \(q\mid p\)。因此

\[
\bar k(I)\cap R=\bar k[I].
\]

结合上一节便得 \(R^{\operatorname{SL}_2}=\bar k[I]\)。

### 8.4 任意域下降

group-scheme invariants 是 coaction 与 trivial coaction 之差的 equalizer。
域扩张是 flat 的，所以 equalizer 与 \(k\to\bar k\) 的 base change 相容：

\[
(k[X]^{\operatorname{SL}_2})\otimes_k\bar k
\simeq
(\bar k[X])^{\operatorname{SL}_{2,\bar k}}.
\]

\(J,F,\Delta\) 都定义在 \(k\) 上，faithful descent 最终给出上一节的三条
全次数 invariant-ring 公式。

随包的次数 \(12/16\) 计算只是独立回归，不参与这条全次数证明。

## 9. rigidified semistable homogeneous stacks

### 9.1 orbit map 的 fppf 论证

在代数闭域上，每个 semistable locus 只有一个
\(\operatorname{PGL}_2\)-几何轨道。取定义在基域上的 split representative。
一般的 algebraic-group orbit theorem 把

\[
\operatorname{PGL}_2/\mathcal S
\longrightarrow \mathbf P(X)^{ss}
\]

实现为 locally closed immersion，且
\(\operatorname{PGL}_2\to\operatorname{PGL}_2/\mathcal S\) 是 fppf
\(\mathcal S\)-torsor。基变到 \(\bar k\) 后，该 immersion 覆盖
semistable open 的全部几何点；它因而是具有相同底空间的 closed
immersion。目标是 reduced，定义这个 closed immersion 的 ideal 之 radical
为零，故 ideal 本身为零；于是该 immersion 是同构。该同构再由
\(\bar k/k\) 的 faithfully flat descent 降回 \(k\)。于是

\[
\boxed{
[\mathbf P(X)^{ss}/\operatorname{PGL}_2]\simeq B\mathcal S.}
\]

这一步排除了从“一个几何点轨道”未经 scheme-theoretic 检查直接跳到
classifying stack 的漏洞。

### 9.2 三种特征

| 特征 | semistable 条件 | rigidified stabilizer | 到一点的性质 |
|---|---|---|---|
| \(0\) 或 \(p>3\) | \(\Delta\ne0\) | 常值 \(S_3\) | good、adequate |
| \(2\) | \(J\ne0\) | 常值 \(S_3\) | adequate、非 good |
| \(3\) | \(F\ne0\) | rank-six 非约化 \(\mathcal S_1\) | good、adequate |

特征二中 \(S_3\) 的阶被特征整除，所以不是 linearly reductive；但它是
finite flat，故 geometrically reductive，因而 \(BS_3\to\operatorname{Spec}k\)
adequate。

特征三中

\[
\mathcal O(\mathcal S_1)
=k[x,x^{-1},z]/(z^3,z^2-x^2(x^2-1)).
\]

其 reduced subgroup 为 \(\mu_2\)，identity component 的 rank 为 \(3\)。
由 stabilizer 的正确矩阵参数化，恒等点切向生成元是

\[
M=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\qquad M^2=I,
\qquad M^{[3]}=M.
\]

所以 connected rank-three subgroup 是 multiplicative 的 \(\mu_3\)，不是
\(\alpha_3\)。reduced \(\mu_2\) 给出分裂：

\[
1\longrightarrow\mu_3\longrightarrow\mathcal S_1
\longrightarrow\mu_2\longrightarrow1.
\]

它是 locally well-split finite group scheme。Abramovich--Olsson--Vistoli,
Theorem 2.19 因而说明 \(\mathcal S_1\) linearly reductive；该条件也可由
geometric fibers 检查并 fpqc 下降。故 rigidified char-three semistable
stack 到一点是 good。

完整 DG semistable stack 则需把 \(\mathcal S\) 替换为含 \(N\) 与
\(W\simeq\mathbb G_a^4\) 的完整稳定子；第 2 节已说明它从不 good 或
adequate。

## 10. \(\operatorname{Proj}\) 一点与 stack 信息边界

相应 invariant ring 都是单生成元正分次多项式环，所以

\[
\operatorname{Proj}k[\Delta]
=\operatorname{Proj}k[J]
=\operatorname{Proj}k[F]
=\operatorname{Spec}k.
\]

使用 \(\mathcal O(2)\) 时得到相应 Veronese，\(\operatorname{Proj}\) 仍相同。
这个点只记录 GIT closure-equivalence；它不记录：

1. strict \(k\)-轨道因 étale cubic algebras、平方类或 Frobenius descent
   产生的分裂；
2. rigidified semistable stack 的 \(S_3\) 或 \(\mathcal S_1\) torsor/inertia；
3. 完整 DG 栈额外的相对 \(BN\)-gerbe。

因此“\(\operatorname{Proj}\) 是一点”绝不等于“同构类只有一个”或“stack
平凡”。

## 11. root/filtered strata 与开放问题

- \(\operatorname{char}k\ne3\)：射影线性栈有 triple-root、
  double-plus-simple、squarefree 三个几何 root strata；只有 squarefree
  stratum semistable。特征二仍有这三个 reduced strata，但 discriminant
  scheme 是 \(J^2=0\)。
- \(\operatorname{char}k=3\)：ordinary-root 语言丢失 \(B,C\)，必须改用
  \(Q=(A,D)\) filtration 与 \(F\)；四个非零几何轨道中仅 \(F\ne0\) 的一轨
  semistable。
- strict \(k\)-轨道分裂是 classifying stack 的 torsor/descent 数据，不把
  GIT 点商变成正维 scheme。

仍开放：

1. 允许任意 non-locally-separated target 时是否存在怪异 coarse moduli；
2. unstable strata 的最佳分层 adequate/good 拼接；
3. imperfect characteristic three 非有理 stabilizer forms 的完整 gerbe
   descent；
4. quotient-stack 分层与 DG coproduct/不可分解分解的函子化联系。

## 12. 可复现命令

在本目录运行：

```powershell
python -B .\CodexAIGC.verify_q005_affine_moduli.py
python -B .\CodexAIGC.verify_q005_affine_moduli.py --check-only
```

验证器检查：

1. 特征二 \(J(h\star T)=\det(h)J(T)\)；
2. 特征三 \(F(h\star T)=\det(h)^2F(T)\)；
3. 特征二次数 \(0,\ldots,12\)、特征三次数 \(0,\ldots,16\) 的
   group-scheme \(U^+,U^-\) 与 torus invariant 空间维数；
4. \(\mathbb F_2,\mathbb F_3\) projective strict orbit 与 semistable census；
5. 原始/clean 文献文本、PDF hashes、隔离 literature DB、证书与 manifest。
