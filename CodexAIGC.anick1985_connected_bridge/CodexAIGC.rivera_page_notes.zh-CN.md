# Rivera v3 逐页审读与桥接页码笔记

## Manuel Rivera, arXiv:2607.09667v3（全文 2 页）

### PDF p.1

论文先固定 cobar `Ω(C)`：底层为 `s^{-1}\bar C` 上的自由关联分次代数，微分由 coalgebra differential 与 coproduct 作为导子延拓；对单顶点 simplicial set 的非退化 `n`-simplex，给出显式微分公式（提取文本 28–45）。Theorem 1 引用 Rivera–Zeinalian，把合适单顶点 simplicial set 的 cobar 与 based Moore-loop chains 自然准同构（52–57）。Theorem 2 声明一般 semifree finitely presentable associative DGAs 的 quasi-isomorphism 不可判定（59–60），证明从有限群表示的 triviality problem 归约：有效构造有限单顶点 2-skeletal `K'_P`，再得到 `K_P` 与 `A_P=ΩC_*(K_P;R)`（61–75）。非退化 1-simplices 经 `s^{-1}` 成为 degree 0 generators，因此该对象通常不满足 `A_0=R`。

### PDF p.2

证明用 Hochschild homology 与 free-loop-space 的 `H_0` 识别群的共轭类；若与基准 DGA 准同构，则群只有一个共轭类，从而平凡（提取文本 76–93）。Remark 1 由 Hochschild homology 的 Morita invariance 把不可判定性延至 derived Morita equivalence（96–98）。Remarks 2–4 强调 cobar 不保持任意 coalgebra quasi-isomorphism，并给出非单连通/plus-construction 警告（99–110）；这也提醒不能把 space-level equivalence 与 cobar-DGA equivalence随意互换。Remark 5（111–115）明确把 strict connected、非负 semifree associative DGA 的 quasi-isomorphism / derived Morita 两问列为 open，并只称 Anick `[1]` 为 related results。

**全文判读：** Rivera 的一般定理与 connected open statement 没有矛盾；degree-zero group generators 是分界线。对本任务最关键的原文定位是 PDF p.2 / txt 111–115。

## Rivera–Zeinalian, arXiv:1612.04801（靶向审读）

### PDF pp.2–3

摘要及引言说明：对 pointed path-connected `X`，normalized singular chains 的 cobar 与 Moore based-loop chains 弱等价；对 0-reduced `S`，`Λ(S)(x,x)≅ΩQ_Δ(S)`（提取文本 67–71）。作者特别区分 simply connected 情形：cobar 一般不保持 coalgebra quasi-isomorphism；若 coalgebra 满足 `C_0≅k, C_1=0`，则相应不变性成立，并可用一个没有非退化 1-simplices 的 simplicial model 代替 singular chains（119–126）。这正是 strict `A_0=k` 的模型入口。

### PDF p.16

Theorem 7.1（文本 841–843）给出 `Λ(S)(x,x)≅ΩQ_Δ(S)` 的 DGA 同构；这是识别 cubical rigidification 与 classical cobar 的代数支点。

### PDF p.22

Corollary 9.2（文本 1191–1195）给出任意 pointed path-connected `X` 的 `ΩQ_Δ(Sing(X,b))` 与 Moore-loop chains 的弱等价。Remark 9.3（文本 1197–1207）进一步明确：当 `S_0={x}` 且 `S_1` 只有退化 1-simplex时，`ΩQ_Δ(S)` 与 `S_*(Ω^M_x|S|;k)` 作为 DGAs 弱等价。

**靶向判读：** 这些结果足以证明“有限 1-reduced simplicial input → 有限 strict-connected semifree DGA model”的条件引理；它们不提供“任意同一底层 rational homotopy type ↔ associative DGA quasi-isomorphism”的双向分类定理。

## Manolescu–Rozenblyum, arXiv:2605.08122（边界侧证）

提取文本 116–121 明列 degree 0 generators `x_1,…,x_n`，并写 `A_0=R⟨x_1,…,x_n⟩`。所以其一般不可判定构造同样不属于 Rivera Remark 5 的 strict connected (`A_0=R`) 子类。
