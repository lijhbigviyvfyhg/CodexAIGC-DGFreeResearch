# Weighted cancellation 新结论：冻结摘要

## 纸笔定理（任意域）

1. 严格 DG 同构类中，存在纯线性 presentation \(d(V)\subseteq V\) 的类构成
   coproduct 子幺半群；由 \(Q(A)\) 给出它与有限维正分次复形直和幺半群的同构。
2. 该子幺半群是自由交换幺半群。自由原子是单次数 sphere blocks
   \(\mathbb T(S_n)\) 与相邻次数 contractible disk blocks \(\mathbb T(D_n)\)；所以
   三个 operand 都可线性化时 cancellation 成立。
3. 若固定 weight support \(S\) 满足
   
   \[
   (S\cup(S+1))\cap\Sigma_{\ge2}(S)=\varnothing,
   \]
   
   则所有对象、态射和任何 ambient coproduct 因子都自动线性。因此这是相对于
   整个 weighted tensor DG 范畴的 restricted-profile Krull--Schmidt 与
   cancellation 定理。
4. 特别地，对每个 \(m\ge2\)，所有生成元权重位于 \([m,2m-2]\) 的对象组成一个
   新的任意域无限族。

非线性三角 automorphism 不破坏“同构类”结论：它在 \(Q\) 上仍给链同构；但它
说明不能把一般纯线性对象的整个 morphism 范畴直接等同于复形范畴。

## Sharp boundary

\([m,2m-2]\) 的自动线性上界不能无条件提高到 \(2m-1\)：

\[
|x|=m,\quad |z|=2m-1,\quad dx=0,\quad dz=x^2
\]

给出平方零但不可线性化的对象。它不是 cancellation 反例。

## 双实现有限回归

在 \(\mathbf F_2\)、weights \(\{4,5,6\}\)、每度维数 \(0,1,2\) 的 27-profile
完整窗口中，两套独立表示得到：499 个 raw candidates、207 个平方零复形、61 个
完整换基轨道；318 个稳定化映射、443 个 source-class evaluations 中 collision
为 0。共同 payload SHA256 为
`e84efb5fffc2eb8f59257649d65741bfbe0857b4153042556d3227f358b29334`。

有限数字只作回归；任意域定理由纸笔证明给出。

