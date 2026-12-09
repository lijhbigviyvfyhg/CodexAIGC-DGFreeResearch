# Q005 frontier 2 文献笔记

## 1. 调研口径

候选集 16 项，精读核心 8 组：Alper good、Alper adequate、Rydh、AHLH、AOV 与 corrigendum、ACV、Keel–Mori、Giraud/Stacks gerbe。其余用于局部结构与术语交叉核验。只把 primary theorem 当作结论来源；搜索摘要只用于导航，最终 metadata 由 arXiv、期刊官网、DOI 页面或作者主页复核。

## 2. 精读摘要

### 2.1 Jarod Alper, *Good moduli spaces for Artin stacks*

- §3–4：cohomologically affine 与 good moduli 的定义；flat base change足以得到本包的 \(\Theta\times X\to X\)。
- §6，Theorem 6.6：若源是 locally noetherian Artin stack，则 good moduli map 对到**任意 algebraic space** 的 morphisms universal。定理文字没有 locally separated 限制。
- §6 saturated opens：good moduli 的 open restriction要由 target open 拉回；本例全 affine moduli 是点，semistable proper open不 saturated。
- §7：tame/coarse 的点分离性质提醒 good moduli 通常只分 orbit-closure equivalence，不能与 coarse 混同。
- 对本包的作用：把相对 \(\Theta\times X\to X\) 的两个截面严格等同，随后用 atlas descent 得 Theorem A1。不是只做几何点论证。

出版信息：Annales de l'Institut Fourier 63 (2013), no. 6, 2349–2402，DOI 10.5802/aif.2833，arXiv:0804.2242。

### 2.2 Jarod Alper, *Adequate moduli spaces and geometrically reductive group schemes*

- §5–6：adequate moduli 的代数性质与 base change/descent。
- §7，Theorem 7.2.1：universality 只声明对 locally separated 或 Zariski-locally affine diagonal algebraic spaces。§7 开头明确说 arbitrary target 只是作者相信的推广。
- Remark 7.1.3：bug-eyed affine line说明“正确点、拓扑、函数”三条件不足以自动给 arbitrary-target universality；这不是 adequate map 本身的反例，引用时必须保留这个逻辑边界。
- §9.1，Theorem 9.1.4：geometrically reductive group的 affine quotient到 invariant spectrum adequate。
- §9.3，Proposition 9.3.4：locally noetherian stack若有 adequate moduli，closed stabilizers geometrically reductive。
- §9.4，Theorem 9.4.1：geometrically reductive group的 subgroup若 homogeneous quotient affine，则 subgroup geometrically reductive；用于 characteristic three 非约化 stabilizer先降到 reduced subgroup。
- §9.7，Theorems 9.7.5–9.7.6：smooth connected affine群 geometrically reductive当且仅当 reductive；一般版本还记录 component group。
- 对本包的作用：rigidified affine/nullcone adequate；完整 DG 栈因零点 stabilizer含 \(\mathbb G_a^4\) 而不可能对任何 target adequate。

出版信息：Algebraic Geometry 1 (2014), no. 4, 489–531，DOI 10.14231/AG-2014-022，arXiv:1005.2398。

### 2.3 David Rydh, *Existence and properties of geometric quotients*

- §2，Remark 2.8：schemes 的 geometric quotient 在 algebraic spaces 范畴未必 categorical；不能从 geometric/invariant point set直接推出 arbitrary-target universality。
- §3，Theorem 3.16：universally open/proper/integral geometric quotient对 locally separated target categorical；若 quotient strongly geometric，则在对应条件下可对任意或 quasi-separated target categorical。所有括号量词必须按 theorem 原文保留。
- §6，Definition 6.8 与 Proposition 6.7：coarse space对应 strongly geometric/categorical结构。
- Theorem 6.12：finite stabilizer的 flat groupoid存在强 geometric/categorical quotient，是 Keel–Mori 的增强版。
- Example 6.15：非分离 algebraic spaces 会产生 quotient pathology，说明旧 Q005 的谨慎有文献依据；但本包用特殊 Θ 收缩另行关闭该缺口。

出版信息：Journal of Algebraic Geometry 22 (2013), no. 4, 629–669，DOI 10.1090/S1056-3911-2013-00615-3，arXiv:0708.3333。

### 2.4 Jarod Alper, Daniel Halpern-Leistner, Jochen Heinloth, *Existence of moduli spaces for algebraic stacks*

- §2.3：\(\Theta=[\mathbb A^1/\mathbb G_m]\) 与 \(B\mathbb G_m\) 到 base 是 good moduli；这是本包相对收缩的标准对象。
- §3.4，Definition/Remark 3.26：\(\Theta\)-surjective 正是 filtration lifting。
- Lemma 3.32：在 finite-type locally reductive adequate情形，open saturated当且仅当 inclusion \(\Theta\)-surjective。
- Theorem 4.1：affine diagonal下 good/adequate existence的 closed stabilizer、\(\Theta\)-reductive、unpunctured inertia 条件。
- Lemma 4.4：Zariski patches 的 moduli gluing要求每个 inclusion \(\Theta\)-surjective。
- 对本包的作用：标量 filtration把 semistable \(T\) 退化到 unstable \(0\)，所以 semistable inclusion不满足 gluing 假设。该文献解释“为什么不能按 strata 随意粘”；真正的任意 target 不可区分性由 Theorem A1 给出。

出版信息：Inventiones Mathematicae 234 (2023), no. 3, 949–1038，DOI 10.1007/s00222-023-01214-4，arXiv:1812.01128v5。

### 2.5 Dan Abramovich, Martin Olsson, Angelo Vistoli, *Tame stacks in positive characteristic*，及 corrigendum

- Proposition 2.6：linear reductivity在任意 base change 下保持，并可沿 flat surjective cover下降。
- Definition 2.9、Proposition 2.10：well-split/locally well-split 与 linear reductivity。
- Lemma 2.11：有限 locally well-split group在域上可经有限纯不可分 extension分裂 connected–étale sequence，再经有限 separable extension变 well-split。
- Remark 2.12：给出 imperfect field 上 \(C_2\rtimes\mu_p\) 的非平凡 form，直接支持本包必须使用 fppf 而非仅 Galois descent。
- Theorem 2.19：finite flat finitely presented group linearly reductive、locally well-split及 geometric-fiber条件等价。
- Appendix A，Theorem A.1：对 normal flat finitely presented inertia subgroup做一般 rigidification；原栈是 fppf gerbe，automorphism kernel精确是该 subgroup。这里没有 central 假设。
- 2014 corrigendum：Lemma 2.14 第二个 Lie-algebra proof 应删除；第一个 cotangent-complex proof保留。Prop. 3.6 的 deformation 段落替换。Theorem 2.19 与 Appendix A 未被撤销。

出版信息：Annales de l'Institut Fourier 58 (2008), no. 4, 1057–1091，DOI 10.5802/aif.2378，arXiv:math/0703310；corrigendum AIF 64 (2014), no. 3, 945–946，DOI 10.5802/aif.2869。

### 2.6 Dan Abramovich, Alessio Corti, Angelo Vistoli, *Twisted bundles and admissible covers*

- §5.1 给出经典 central rigidification。
- Theorem 5.1.5 中，rigidification不改变到 algebraic spaces 的 coarse/universal信息。
- 对本包的作用主要是历史与 central 特例核验；因为 \(K\) 对 \(W\) 权 \(-1\)，完整 kernel \(N=W\rtimes K\) 非 central，实际应引用后来的 AOV Appendix A。

出版信息：Communications in Algebra 31 (2003), no. 8, 3547–3618，DOI 10.1081/AGB-120022434，arXiv:math/0106211。

### 2.7 Seán Keel, Shigefumi Mori, *Quotients by groupoids*

- 主定理处理 proper action/flat groupoid与 finite stabilizers，产生 separated algebraic-space quotient。
- 对本包的负面信息同样重要：\([X/\widetilde G]\) 在零点有正维 \(\widetilde G\) inertia，故 Keel–Mori existence theorem不适用；不能把“不满足假设”误说成 theorem 直接证明不存在。
- 不存在性在本包由 Theorem A1 加两个几何同构类独立证明。

出版信息：Annals of Mathematics 145 (1997), no. 1, 193–213，DOI 10.2307/2951828，arXiv:alg-geom/9508012。

### 2.8 Jean Giraud, *Cohomologie non abélienne*；Stacks Project gerbe/torsor sections

- Giraud 第 III 章组织 torsors 与 nonabelian \(H^1\)；第 IV 章组织 bands/liens、gerbes 与 nonabelian \(H^2\)。非阿贝尔 band的 \(H^2\) 是 gerbe 类的语言，不应当成普通群。
- Stacks Project Tag 06QD：gerbe 的 isomorphism-class presheaf之 fppf sheafification是 algebraic space；Tag 06QH：gerbe fppf-locally呈 \([U/G]\)。
- Tags 0497、04UV：torsor与 quotient stack 的 fppf描述；用于 homogeneous space的 pointed \(H^1\) exact sequence。
- Stacks Project 当前并未替代 Giraud 的完整 nonabelian \(H^2\) 分类，所以本包对 C3 的最终引用仍是 Giraud。

书目信息：Springer Grundlehren 179 (1971)，DOI 10.1007/978-3-662-62103-5。Stacks Project 是持续更新的 primary reference，按 tag 固定定位。

## 3. 候选但非核心精读

### 3.1 Alper, *Local properties of good moduli spaces*

Theorem 1.3/§5 的局部 gluing依赖 stabilizer-preserving、universally weakly saturated等条件；支持“局部 quotient 不会自动粘”。Tohoku Mathematical Journal 64 (2012), 105–123，DOI 10.2748/tmj/1332767342，arXiv:0904.3358。

### 3.2 Alper–Hall–Rydh, *A Luna étale slice theorem for algebraic stacks*

主定理在 linearly reductive stabilizer附近给 étale quotient chart。full DG stabilizer含 unipotent radical，不能据此得到 full stack 的 LR slice。Annals of Mathematics 191 (2020), 675–738，DOI 10.4007/annals.2020.191.3.1，arXiv:1504.06467。

### 3.3 Alper–Hall–Rydh, *The étale local structure of algebraic stacks*

提供更一般局部 quotient与 adequate/good局部结构，作为 AHLH 引用链的候选补充；本包未把它作为新结论唯一依据。arXiv:1912.06162。

### 3.4 Matthieu Romagny, *Group actions on stacks and applications*

系统处理 algebraic stacks 上的 group action、fixed points 与 quotient stacks；用于术语与 quotient construction交叉核验。Michigan Mathematical Journal 53 (2005), no. 1, 209–236，DOI 10.1307/mmj/1114021093，arXiv:math/0305243。

## 4. 综合判断

1. 旧 Q005 对 arbitrary non-locally-separated target 保守，是因为 adequate/Rydh 的一般 universality确有 target 条件；但正权收缩提供了本例专用的更强相对 Θ 论证。
2. full gerbe 与 rigidified stack 对 algebraic-space-valued Hom 相同，却在 adequate/good 上完全不同；closed-stabilizer obstruction 是最短的严格证据。
3. imperfect characteristic three 的“非有理性”至少有三层：stabilizer form、torsor/orbit、nonneutral gerbe。只有第三层才自然进入 Giraud \(H^2\)。
4. 目前最有价值的后续计算是 \(\underline{\operatorname{Aut}}(\mathcal S_1)\) 与实际 descent cocycle，而不是继续寻找 coarse target。
