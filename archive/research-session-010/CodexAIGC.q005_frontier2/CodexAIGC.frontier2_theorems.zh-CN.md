# Q005 frontier 2：任意 algebraic-space categorical quotient、分层 moduli 与 imperfect characteristic three gerbe descent

## 0. 结论等级与导入边界

本文件把三类事实严格分开：

1. **导入的冻结结果**：参数表示、群扩张、全次数 invariant ring、projective semistable orbit 与 stabilizer 表；
2. **本包新证明**：相对 Θ 收缩、任意 algebraic-space categorical universality、无任何 coarse moduli、gerbe 的 algebraic-space-valued Hom 下降；
3. **分类框架而非已算完的分类**：imperfect characteristic three 的具体 fppf cocycle、全部非有理 strict orbit 与非中性 gerbe 类尚未逐一计算。

除非另行声明，\(k\) 是任意域，所有 stack 都在 \(k\) 上，coarse moduli space 指 target 为 algebraic space、对几何点同构类给出双射并满足通常 universality 的 coarse space。

## 1. 参数表示和三层群

令 \(V\) 为二维 \(k\)-向量空间，

\[
X=\Gamma^3(V)\simeq\mathbf A_k^4,\qquad H=\operatorname{GL}(V),
\]

并令 \(H\) 以 twisted cubic action

\[
\rho(h)=\det(h)^{-1}h^{\otimes 3}
\]

作用于 \(X\)。translation-rigidified 线性群是

\[
G_0=\operatorname{GL}(V)\times\mathbb G_m,\qquad
(P,s)\cdot T=sP^{\otimes3}T,
\]

其到有效群的满射为

\[
\Phi(P,s)=s\det(P)P,\qquad
K=\ker\Phi=\{(tI,t^{-3})\}.
\]

完整 DG automorphism group 是

\[
\widetilde G=W\rtimes G_0,\qquad W\simeq(V^{\otimes2},+)\simeq\mathbb G_a^4.
\]

这里 \((P,s)\) 对 \(W\) 的作用为 \(h\mapsto sP^{\otimes2}h\)，故 \(K\) 以权 \(-1\) 作用于 \(W\)。令

\[
N=W\rtimes K.
\]

冻结计算给出 split exact sequence

\[
1\longrightarrow N\longrightarrow\widetilde G
\longrightarrow H\longrightarrow1,\qquad
\widetilde G\simeq N\rtimes H,
\]

其中 \(N\) 对 \(X\) 作用平凡。因此

\[
\pi:[X/\widetilde G]\longrightarrow[X/H]
\]

是相对 \(BN\)-gerbe。它是 neutral/split gerbe，但 \(H\) 非平凡地作用于 \(N\)，所以一般不是与固定 \(BN\) 的直积。

## 2. 新定理 A：相对 Θ 收缩给出任意 target 的 categorical quotient

### Theorem A1（相对 Θ 收缩）

设 \(Q\) 是有限型 affine \(k\)-group scheme，作用于有限型 \(k\)-algebraic space \(Y\)。假设：

1. 存在一参数子群 \(\lambda:\mathbb G_m\to Q\)；
2. \(\lambda\)-作用延拓为 monoid action \(\mathbb A^1\times Y\to Y\)；
3. \(0\) 把整个 \(Y\) 收缩到同一个 \(k\)-点 \(y_0\)；
4. \([Y/Q]\) 是 locally noetherian Artin stack。

则结构映射

\[
[Y/Q]\longrightarrow\operatorname{Spec}k
\]

对**任意 algebraic space** \(Z\) 是 categorical：自然映射

\[
\operatorname{Hom}(\operatorname{Spec}k,Z)
\longrightarrow\operatorname{Hom}([Y/Q],Z)
\]

是双射。这里 Hom 是到零截断 target 的 morphism 集；不存在需要另行选择的非平凡 2-isomorphism。

#### 证明

令

\[
\Theta=[\mathbb A^1/\mathbb G_m]
\]

使用标准收缩作用。由 \(\mathbb G_m\) linearly reductive，\(\Theta\to\operatorname{Spec}k\) 是 good moduli space。其沿 \(Y\to\operatorname{Spec}k\) 的 base change

\[
p:\Theta\times Y=[(\mathbb A^1\times Y)/\mathbb G_m]\longrightarrow Y
\]

仍是 good moduli space；在本域上该 base change 是 flat，亦可直接由相对 invariant functor 检查。源是 locally noetherian。Alper, *Good moduli spaces for Artin stacks*, Theorem 6.6 因而说明：\(p\) 对到任意 algebraic space 的映射 universal，完全不要求 target locally separated。

记

\[
F:\mathbb A^1\times Y\longrightarrow Y,\qquad F(a,y)=a\cdot y.
\]

在源上令 \(\mathbb G_m\) 作用为 \(u\cdot(a,y)=(ua,y)\)，在靶上经 \(\lambda:\mathbb G_m\to Q\) 作用。monoid action 与 \(\lambda\) 的相容性逐点给出

\[
F(ua,y)=(ua)\cdot y=\lambda(u)\cdot(a\cdot y)=\lambda(u)\cdot F(a,y),
\]

所以 \(F\) 是 \(\lambda\)-equivariant，并诱导

\[
\Psi:\Theta\times Y\longrightarrow[Y/Q],\qquad
(a,y)\longmapsto a\cdot y.
\]

给定 \(f:[Y/Q]\to Z\)，复合 \(f\circ\Psi\) 唯一写成 \(g\circ p\)，其中 \(g:Y\to Z\)。记 \(q:Y\to[Y/Q]\) 为 atlas，\(c_{y_0}:Y\to Y\) 为常值 \(y_0\) 映射。取由平凡 torsor 给出的两截面

\[
s_1,s_0:Y\longrightarrow\Theta\times Y.
\]

二者与 \(p\) 的复合都等于 \(\operatorname{id}_Y\)。由平凡 torsor 上的 equivariant 映射，存在 canonical \(2\)-isomorphisms

\[
\Psi\circ s_1\Longrightarrow q,
\qquad
\Psi\circ s_0\Longrightarrow q\circ c_{y_0}.
\]

因此

\[
f\circ q\simeq g\simeq f\circ q\circ c_{y_0}.
\]

这里 \(Z\) 是 algebraic space，作为 fppf stack 是零截断的，故上述 \(2\)-isomorphisms 若存在便唯一；等价地，这些关系在通常的 Hom 集中就是等式。于是 \(f\) 沿 fppf atlas \(q\) 的 pullback 等于 \(f(y_0)\) 给出的常值映射。algebraic spaces 是 fppf sheaves，沿 atlas 的 descent 是 faithful，所以 \(f\) 本身唯一经 \(\operatorname{Spec}k\) 分解。零点 \(y_0\) 给出截面，保证该分解唯一。证毕。

### Corollary A2（Q005 三栈的 unrestricted categorical quotient）

在第 1 节的三种群上，取

\[
\lambda_H(t)=tI,\qquad
\lambda_{G_0}(t)=(tI,t^{-2}),\qquad
\lambda_{\widetilde G}(t)=(0,tI,t^{-2}).
\]

标量指数逐项为

\[
\det(tI)^{-1}(tI)^{\otimes3}=t^{-2}t^3=t,
\qquad
t^{-2}(tI)^{\otimes3}=t.
\]

所以三条一参数子群都以权 \(+1\) 作用于 \(X\)，且 \(\mathbb A^1\) 标量乘法把 \(X\) 收缩到 \(0\)。Theorem A1 给出

\[
\operatorname{Hom}(\operatorname{Spec}k,Z)\simeq
\operatorname{Hom}([X/H],Z)\simeq
\operatorname{Hom}([X/G_0],Z)\simeq
\operatorname{Hom}([X/\widetilde G],Z)
\]

对每个 algebraic space \(Z\) 成立。故三者的全范畴 categorical quotient 都是一个点，任意特征均成立。

这不是从 affine invariant ring 或 adequate universality 的 target 限制外推而来；它是对任意 target 的独立相对 Θ 证明。尤其，Alper adequate Theorem 7.2.1 只覆盖 locally separated 或 Zariski-locally affine diagonal targets 的一般限制，在本特殊正权收缩表示中已被 Theorem A1 补足。

### Corollary A3（任意 algebraic-space coarse moduli 均不存在）

三种 quotient stack 都没有 algebraic-space coarse moduli space，不对 target 加 separated、locally separated、quasi-separated 或 diagonal 条件。

证明：在代数闭包 \(\bar k\) 上，\(0\) 与任意 \(T\ne0\) 是不同的几何同构类，因为线性群作用不可能把零向量送到非零向量，且 \(N\) 对参数作用平凡。Corollary A2 说明每个 algebraic-space-valued morphism 都是常值，因而必把这两个类送到同一点；这与 coarse space 对几何同构类的双射条件矛盾。证毕。

## 3. gerbe 到 algebraic spaces 的 Hom 下降

### Theorem A4（fppf gerbe 的零截断 target 下降）

若 \(\pi:\mathcal E\to\mathcal Y\) 是 fppf gerbe，\(Z\) 是 algebraic space，则 pullback

\[
\pi^*:\operatorname{Hom}(\mathcal Y,Z)\longrightarrow
\operatorname{Hom}(\mathcal E,Z)
\]

是双射。

证明要点：fppf-locally 在 \(\mathcal Y\) 上选择 gerbe 的对象；从 \(\mathcal E\) 到零截断 fppf sheaf \(Z\) 的映射自动在所有对象同构及 automorphism 上取相同值；局部值在双重交上唯一相容，因 algebraic spaces 的 fppf descent 降为 \(\mathcal Y\to Z\)。唯一性由 gerbe 的 fppf 局部非空性和 descent 得到。Stacks Project, Tags 06QD、06QH 给出 isomorphism-class sheafification 与局部 \([U/G]\) 描述。

对本例，AOV Appendix A, Theorem A.1 适用于 normal flat finitely presented inertia subgroup \(N\)，说明 rigidification 是 fppf gerbe；不要求 \(N\) central。ACV Theorem 5.1.5 只应作为 central rigidification 的先例，不能替代这里的 normal-subgroup 版本。

Theorem A4 也说明 full stack 与 rigidified stack 对 algebraic-space-valued functors 完全相同，但 good/adequate 性质并不随 gerbe 上拉。

## 4. 问题 B：affine、unstable、semistable 与拼接边界

### Theorem B1（整个 affine stack）

对有效线性栈与 translation-rigidified 线性栈：

1. 中央 \(\mathbb G_m\) 对 \(k[X]\) 的正次数部分给出非零权，故 \(k[X]^H=k\)，且 \(k[X]^{G_0}=k\)；
2. \(H\) 与 \(G_0\) 是 reductive，Alper adequate Theorem 9.1.4 给出到一点的 adequate moduli space，任意特征成立；
3. 特征零时二者 linearly reductive，故到一点 good；正特征时 \(\operatorname{GL}_2\) 非 linearly reductive，所以不是 good；
4. 不论特征，Theorem A1 还说明这个点对任意 algebraic spaces categorical。

对完整 DG stack，结构映射到一点虽由 Theorem A1 categorical，却从不 adequate，因而也从不 good。事实上，零参数给出 closed residual gerbe，其 stabilizer 是 \(\widetilde G\)。该群 smooth、connected、affine，且有非平凡 unipotent radical \(W\simeq\mathbb G_a^4\)，故非 reductive；Alper adequate Theorem 9.7.5 排除 geometric reductivity。若存在任何 adequate moduli map 到任何 algebraic space，Prop. 9.3.4 会强制每个 closed-point stabilizer geometrically reductive，矛盾。

### Theorem B2（affine unstable cone）

令 \(X^{\mathrm{us}}\subset X\) 是由全部正次数 projective invariants 消失定义的 affine nullcone，包含 \(0\)。这是 \(H\)-stable closed affine cone，标量仍以正权收缩。于是

\[
[X^{\mathrm{us}}/H]\longrightarrow\operatorname{Spec}k,\qquad
[X^{\mathrm{us}}/G_0]\longrightarrow\operatorname{Spec}k
\]

任意特征 adequate、特征零 good，并且任意特征对全部 algebraic spaces categorical。

这是一条**闭锥整体**结论，不表示每个 locally closed root/orbit stratum 的 stabilizer 都 geometrically reductive。某些单独 strata 含 additive/unipotent stabilizer，不能据闭锥的 adequate point 反推其 classifying stack adequate。

完整 unstable stack 仍含零点的 \(\widetilde G\)-stabilizer，所以不存在任何 adequate/good moduli map。

### Theorem B3（semistable homogeneous stack）

冻结 Q005 的 scheme-theoretic homogeneous-space 证明给出

\[
[X^{\mathrm{ss}}/H]\simeq
[\mathbf P(X)^{\mathrm{ss}}/\operatorname{PGL}_2]\simeq B\mathcal S.
\]

其中第一等价使用中心自由尺度作用。rigidified stabilizer 与到一点性质为：

| 特征 | \(\mathcal S\) | 到一点 |
|---|---|---|
| \(0\) 或 \(p>3\) | 常值 \(S_3\) | good、adequate |
| \(2\) | 常值 \(S_3\) | adequate、非 good |
| \(3\) | rank-six \(\mathcal S_1\simeq\mu_3\rtimes\mu_2\) | good、adequate |

特征三结论使用 AOV Theorem 2.19：\(\mathcal S_1\) finite flat 且 locally well-split，故 linearly reductive。AOV 2014 corrigendum 不撤销该分类定理；它撤销 Lemma 2.14 的第二个 Lie-algebra proof 并修正 Prop. 3.6 的 deformation 段落。

\(G_0\)-版本额外保留 ineffective \(B\mathbb G_m\) 因子，但 \(\mathbb G_m\) linearly reductive，性质同表。完整 semistable residual gerbe 的 stabilizer 是 \(Q=N\rtimes\mathcal S\)，含 normal \(W\)。当特征不等于三时 \(Q\) smooth，其 connected identity component含非平凡 unipotent radical，Alper Theorem 9.7.6 排除 geometric reductivity。当特征为三时先基变到 \(\bar k\)：令 \(Q_{\mathrm{red}}\) 为 reduced subgroup，则 \(Q_{\mathrm{red}}\) 是 smooth affine 群，\(Q/Q_{\mathrm{red}}\) finite，因而 affine。若 \(Q\) geometrically reductive，Alper Theorem 9.4.1 会推出 \(Q_{\mathrm{red}}\) geometrically reductive。又因 \(Q_{\mathrm{red}}/(Q_{\mathrm{red}})^0\) finite，Theorem 9.7.6 会推出 \((Q_{\mathrm{red}})^0\) reductive；但 reduced connected normal subgroup \(W\simeq\mathbb G_a^4\) 落在 \((Q_{\mathrm{red}})^0\) 中，并构成非平凡 unipotent radical，矛盾。因此所有特征下该 closed stabilizer都非 geometrically reductive，完整 semistable stack 从不 adequate/good。

### Theorem B4（不能把 semistable/unstable 的点商拼成分层 algebraic space）

不存在把 semistable 与 unstable 部分送到两个不同几何点的 algebraic-space-valued morphism，更不存在这种 coarse、adequate 或 good 拼接。

一方面，Theorem A1 已说明整个 stack 的任意 algebraic-space-valued morphism都经一点分解。另一方面，AHLH 的 gluing 机制精确解释了标准定理为何不能产生该拼接：对任意 \(T\in X^{\mathrm{ss}}\)，标量 filtration

\[
a\longmapsto aT
\]

在 \(a=1\) 位于 semistable open，在 \(a=0\) 落入 unstable closed cone。因此 semistable open inclusion 不是 \(\Theta\)-surjective，也不是相对于全局点商的 saturated open。AHLH Lemma 3.32 与 Lemma 4.4 的 saturated/\(\Theta\)-surjective gluing 假设失败。

所以“best”必须分语境：

- rigidified 全 affine/unstable 的 adequate 或 good moduli 是坍缩点；
- rigidified semistable 的 stack 信息是 \(B\mathcal S\)，其 moduli point 不记录 torsors/inertia；
- full stack 的点仅是 arbitrary-target categorical quotient，不是 adequate/good；
- 先 rigidify \(N\) 才能恢复 rigidified good/adequate 结论，neutral gerbe 本身不会传递它们。

## 5. 问题 C：imperfect characteristic three 的 stabilizer-gerbe descent

现在假设 \(\operatorname{char}k=3\)，且 \(k\) 不完美。导入冻结参数

\[
T=(1,B,C,t),\qquad t\notin k^3.
\]

令

\[
k'=k(\tau),\qquad \tau^3=t,\qquad
\kappa=C+\tau B+\tau^2\ne0.
\]

\(k'/k\) 是有限 flat radicial cover。冻结 transporter 计算说明

\[
\operatorname{Stab}_H(T)_{k'}\simeq\mathcal S_{\kappa}.
\]

为了把 \(\mathcal S_\kappa\) 进一步标准化为 \(\mathcal S_1\)，一般还需 adjoining \(\sqrt{\kappa}\)；因 \(\kappa\ne0\) 且特征为三，这是次数至多二的 finite étale 步骤。**不能**声称仅纯不可分 \(\tau\)-cover 已把 stabilizer 变成固定 split model。

### C1. stabilizer 的 form：fppf nonabelian \(H^1\)

选定几何 split model \(\mathcal S_1\)。其 \(k\)-forms 由 automorphism fppf sheaf 的非阿贝尔上同调分类：

\[
H^1_{\mathrm{fppf}}\bigl(k,\underline{\operatorname{Aut}}(\mathcal S_1)\bigr).
\]

更具体地，在使 \(S_T\) 与 \(\mathcal S_1\) 同构的 finite fppf cover \(L/k\) 上选择同构；两个 pullback 在 \(L\otimes_kL\) 上的差给出 \(\underline{\operatorname{Aut}}(\mathcal S_1)\)-valued descent cocycle。由于 \(k'/k\) radicial，\(L\otimes_kL\) 可非约化；ordinary Galois 或仅 étale \(H^1\) 看不见这部分数据。

本包没有计算该 automorphism sheaf 或每个 \((B,C,t)\) 的 cocycle，故不把“框架”冒充“完整 forms 表”。

### C2. 同一 homogeneous geometric stratum 内的 strict rational orbits

给定一个 \(k\)-rational basepoint、stabilizer \(S\subset H\)，fppf homogeneous space \(H/S\) 有标准 pointed exact sequence

\[
H(k)\longrightarrow(H/S)(k)\xrightarrow{\delta}
H^1_{\mathrm{fppf}}(k,S)\longrightarrow
H^1_{\mathrm{fppf}}(k,H).
\]

因此

\[
H(k)\backslash(H/S)(k)\simeq
\ker\bigl(H^1_{\mathrm{fppf}}(k,S)\to
H^1_{\mathrm{fppf}}(k,H)\bigr).
\]

对 \(H=\operatorname{GL}_2\)，向量丛的 fppf descent 给出 \(H^1_{\mathrm{fppf}}(k,H)=1\)，故 strict \(k\)-orbit splitting 由 \(H^1_{\mathrm{fppf}}(k,S)\) 控制。这与 C1 的 stabilizer-form \(H^1(k,\operatorname{Aut}S)\) 是两个不同问题。

### C3. residual gerbe：何时需要 nonabelian \(H^2\)

因为当前 \(T\) 本身是 \(k\)-rational object，其 rigidified residual gerbe 是

\[
B S_T,
\]

所以是 neutral gerbe；不存在“对象是否存在”的 \(H^2\) obstruction。此时需要记录的是：

1. band/group form \(S_T\)，由 C1 的 \(H^1(\operatorname{Aut})\) 描述；
2. 该 band 的 torsors/strict rational orbits，由 C2 的 \(H^1(S_T)\) 描述。

只有当研究一个在 \(k\) 上没有 rational representative 的 geometric stratum 或 field-of-moduli residual gerbe 时，才会出现 nonneutral gerbe。其分类应使用 Giraud 的 band/lien 与非阿贝尔

\[
H^2_{\mathrm{fppf}}(k,\mathcal L),
\]

其中 \(\mathcal L\) 是 band；除 band 阿贝尔外，不应把它写成普通群值二阶上同调。

完整 DG residual gerbe 为

\[
B(N\rtimes S_T)\longrightarrow B S_T.
\]

它由 split extension 得到，故同样 neutral，但 \(S_T\) 对 \(N\) 的作用使它通常不是乘积。rigidification 删除 normal \(N\)，而 Theorem A4 说明这种删除不改变到 algebraic spaces 的 Hom；它会改变 inertia、quasi-coherent pushforward 与 good/adequate 性质。

### C4. linear reductivity 的 descent

AOV Proposition 2.6 说明 linear reductivity 可 fpqc 下降；Theorem 2.19 说明 finite flat finitely presented group scheme linearly reductive 当且仅当 locally well-split，也可在 geometric fibers 上检查。Lemma 2.11 与 Remark 2.12 特别表明 imperfect field 上可能必须先做 purely inseparable splitting。因此 \(S_T\) 的 linear reductivity 可在上述 finite fppf splitting cover 上验证后下降，但具体 form 仍不能由几何 fiber 单独恢复。

## 6. 已关闭、仍开放与禁止外推

已关闭：

1. 三种全 affine stack 对任意 algebraic spaces 的 categorical quotient 是一点；
2. 三者都不存在任何 algebraic-space coarse moduli，不需 locally separated 假设；
3. full affine、full unstable、full semistable 均不存在任何 adequate/good moduli map；
4. semistable/unstable 不可能拼成区分两者的 algebraic-space target；
5. imperfect characteristic three descent 应区分 forms 的 \(H^1(\operatorname{Aut})\)、torsors 的 \(H^1(S)\) 与 nonneutral gerbes 的 Giraud \(H^2(\mathcal L)\)。

仍开放：

1. \(\underline{\operatorname{Aut}}(\mathcal S_1)\) 的显式 Hopf algebra 与所有 \((B,C,t)\) 对应的 fppf cocycle；
2. 全部 nonrational strict strata 的 \(H^1(k,S_T)\) 实际计算；
3. 没有 rational basepoint 的 strata 是否在本参数问题中真实出现，以及相应 banded \(H^2\) 类；
4. 这些 gerbe/torsor 数据与 DG coproduct 分解的函子关系。

禁止外推：

- adequate moduli 的一般 arbitrary-target universality 仍不是由 Alper Theorem 7.2.1 给出的；本例的 arbitrary-target 结论来自 Theorem A1 的特殊正权收缩。
- categorical point 不等于 adequate/good point，也不等于 coarse point。
- neutral relative gerbe 不等于 product gerbe。
- geometric stabilizer type 不等于 imperfect field 上的 stabilizer form。
