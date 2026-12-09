# Connected tensor DG algebra 的 coproduct、分解与 cancellation

## 0. 约定与结论分层

固定域 k。本文的对象是 connected cochain associative DG k-algebra

$$
A=(T(V),d), \quad V=\bigoplus_{n>0}V^n, \quad |d|=+1,
$$

其中 V 为有限维分次向量空间，乘法不假设交换。态射是保单位、保持分次并与微分交换的 k-代数态射。coproduct 始终指这个范畴中的余积，即在 k 上 amalgamated 的 free product。

| 层次 | 结论 | 状态 |
|---|---|---|
| 一般 connected tensor DG | T(V) *_k T(W) ≅ T(V ⊕ W)；profile、线性微分直和 | **已证明** |
| 全部生成元在 degree 1 | 对偶为有限维非幺结合代数的直积；存在 Krull–Schmidt、唯一分解与 cancellation | **已证明，任意域** |
| F₂、总 profile (1,1,2) | 80 类中 18 类可分、62 类不可分；没有双重原子分解 | **穷举证明** |
| 一般 weighted profile | cancellation / Krull–Schmidt | **开放** |
| quasi-isomorphism 类 | free product 保持 quasi-isomorphism；原始 profile 与 DG-同构分解不再保持 | **前者已证明；一般 cancellation 开放** |

标准 degree-one 层对应的是**结合、未必交换、未必有单位**的有限维代数。只有加上煤代数的 cocommutativity，有限对偶才是交换代数。

## 1. 定义

1. 因为 A⁰=k 且负次数为零，存在唯一分次增广 ε_A:A→k。记 A₊=ker ε_A。
2. indecomposables 是 Q(A)=A₊/(A₊)²。对 A=T(V)，自然同构 Q(A)≅V。
3. generator profile 是 p_A(n)=dim_k Q(A)ⁿ。
4. 若 A≅B *_k C 且 B,C≠k，称 A 为 coproduct-可分解；否则称为 coproduct-不可分解。
5. DG-isomorphism 是可逆 DG algebra 态射；quasi-isomorphism 只要求诱导同调代数同构。两者不能混用。

微分保持 A₊，且由 Leibniz 公式保持 (A₊)²，所以在 Q(A) 上诱导 degree +1 的线性微分 d_Q。因此 (Q(A),d_Q) 是 DG-同构不变量。

## 2. 余积的显式模型与 universal property

### 定理 2.1

设 A=(T(V),d_V)、B=(T(W),d_W)。在 connected unital associative DG k-algebra 范畴中，

$$
A *_k B \cong (T(V\oplus W),D),
$$

其中 D|_V=d_V、D|_W=d_W，右端把 d_V(v) 与 d_W(w) 分别放入自然子代数 T(V) 与 T(W)。

### 证明

由 tensor algebra 的自由性，把 d_V|_V 与 d_W|_W 唯一延拓成 T(V⊕W) 上 degree +1 的分次导子 D。奇导子的平方 D² 是 degree +2 的导子；它在 V⊕W 上为零，因为分别等于 d_V² 与 d_W²，故在整个 tensor algebra 上为零。

取任意 connected DG algebra C 以及 DG 态射 f:A→C、g:B→C。普通 tensor algebra 的 universal property 给出唯一代数态射 h:T(V⊕W)→C，其限制为 f|_V 与 g|_W。等式 d_C h=hD 在 V⊕W 上成立；两边与乘法的相容性将它延拓到所有张量词。因此

$$
Hom_DGAlg(A *_k B,C)
\cong Hom_DGAlg(A,C)\times Hom_DGAlg(B,C).
$$

这正是 coproduct 的 universal property。∎

### 推论 2.2：profile 与线性部分相加

自然地

$$
Q(A *_k B)\cong Q(A)\oplus Q(B), \qquad
d_Q=d_{Q(A)}\oplus d_{Q(B)}.
$$

所以 $p_{A *_k B}=p_A+p_B$；d_Q 每一度的秩以及 indecomposable complex 的同调维数也相加。特别地，minimal（即 d_Q=0）对象对 coproduct 封闭。

在所有有限 profile 的 DG-同构类之不交并上，[A] ⊞ [B]=[A *_k B] 给出交换幺半群：单位是 [k]，结合律与交换律是在同构类意义下由 coproduct 的典范同构得到的。固定 profile 通常不封闭，例如两个 (1,1,2) 的余积具有 profile (1,1,1,1,2,2)。

## 3. 标准 degree-one 层：严格的 Krull–Schmidt 与 cancellation

设 V=V¹。次数迫使

$$
d|_V=\Delta:V\longrightarrow V\otimes V.
$$

对 v∈V，分次 Leibniz 符号给出

$$
d^2(v)=(\Delta\otimes1)\Delta(v)-(1\otimes\Delta)\Delta(v).
$$

故 d²=0 当且仅当 Δ coassociative。因为 degree-preserving algebra map 在 degree 1 上只能是线性的，DG-同构恰好是对应有限维无 counit 煤代数的同构。

若 B=V*，定义 ⟨fg,v⟩=⟨f⊗g,Δ(v)⟩，则 B 是有限维结合代数，不要求有单位。它交换当且仅当 Δ cocommutative。

### 定理 3.1：coproduct 对偶为直积

若 A_i=(T(V_i),d_i) 均为标准 degree-one 对象，有限对偶代数为 B_i=V_i*，则

$$
(A_1 *_k A_2)^\vee_{\rm gen}\cong B_1\times B_2,
$$

这里左端只表示对生成煤代数 V₁⊕V₂ 取有限对偶，而

$$
(b_1,b_2)(c_1,c_2)=(b_1c_1,b_2c_2).
$$

来自不同因子的 mixed products 为零。证明是：定理 2.1 中的 Δ 在 V₁⊕V₂ 上是 block direct sum，即 Δ(V_i)⊆V_i⊗V_i；有限维线性对偶没有 mixed 乘法项，正是有限直积代数。∎

### 定理 3.2：标准层是自由交换幺半群

固定域 k。标准 degree-one tensor DG algebras 的 DG-同构类在 ⊞ 下构成自由交换幺半群；其自由生成元可取有限维、非零、直接不可分解的结合非幺 k-代数的同构类。因而：

1. 每个标准 DG free algebra 是有限个 coproduct-不可分解对象的余积；
2. 因子的 DG-同构类多重集唯一；
3. cancellation 成立：

$$
A *_k C\cong B *_k C \quad\Longrightarrow\quad A\cong B.
$$

### 证明

有限维非幺代数 R 的直积分解等价于向量空间分解 R=I₁⊕⋯⊕I_r 为双边 ideals；不同 ideals 的交叉乘积自动为零。存在性由维数归纳得到。唯一性使用 Wedderburn–Remak–Krull–Schmidt decomposition theorem：有限维 arbitrary algebra 的两个 indecomposable-ideal 分解具有相同因子数，并在重排后由典范投影给出代数同构。该定理不要求单位，甚至不要求结合性，所以适用于这里的结合非幺代数。

定理 3.1 把这种有限直积分解逐项对偶为标准 DG free algebra 的 coproduct 分解。唯一性说明每个同构类恰由有限支持的“不可分解因子重数函数”决定，即这是自由交换幺半群。自由交换幺半群具有 cancellation。∎

这里使用的文献是 M. Bordemann, *Nondegenerate invariant bilinear forms on nonassociative algebras*, Acta Math. Univ. Comenianae 66 (1997), Theorem 4.3, pp. 194–195：[期刊 PDF](https://www.maths.tcd.ie/EMIS/journals/AMUC/_vol-66/_no_2/_bordema/bordeman.pdf)。该文在定理前明确把 “abelian algebra” 定义为 R²=0，并把 algebra 定义为任意双线性乘法，故不能把这里的结论误读成“只适用于交换幺代数”。

## 4. Weighted 情形：block higher operations 与现有障碍

对一般分次生成空间，可按 tensor length 唯一写

$$
d|_V=\Delta_1+\Delta_2+\cdots,\qquad
\Delta_r:V\longrightarrow V^{\otimes r},\quad |\Delta_r|=1.
$$

由于 V 有限维且每个 d(v) 是有限和，只出现有限多个非零 Δ_r。方程 d²=0 是这些 Taylor components 的一族 quadratic identities。coproduct 对应正交 block sum：

$$
V=V_1\oplus V_2,\qquad \Delta_r(V_i)\subset V_i^{\otimes r},
$$

所有 mixed tensors 的系数为零。

标准层的证明不能直接推广：

1. 一般 DG-同构 T(V)→T(W) 可把生成元送到“可逆线性项 + 高 tensor-length 项”；在 (1,1,2) 中已经出现 z↦γz+h(U,U) 的 triangular 项。
2. 因而 (Δ_r) 的等价不是有限维 multilinear algebra 的 strict linear isomorphism，而带有 nonlinear Taylor terms。
3. classical LR(R,1)-module 的 Krull–Schmidt 证明控制的是有限维 algebra 的 ideal direct sums；它既不控制无限维 tensor algebra 的 free-product factors，也不自动控制上述 nonlinear gauge。

因此本文**不宣称**一般 weighted DG-同构幺半群有 cancellation 或 Krull–Schmidt。

## 5. F₂、profile (1,1,2) 的完整小规模定理

### 计算定理 5.1

在 F₂ 上，考虑 |x|=|y|=1、|z|=2 的全部 connected tensor DG algebra，并按完整的 degree-preserving triangular automorphism group 取 DG-同构类。则：

1. proper profiles 的轨道数为 N_(1)=2、N_(2)=1、N_(1,1)=8、N_(1,2)=7；
2. 80 个 (1,1,2) 轨道中，恰有 18 个是非平凡 coproduct，62 个不可分解；
3. 把 proper factors 递归分解后，每个可分轨道只得到一个不可分解因子同构类多重集；不存在这个有限范围内的 unique-factorization 或 cancellation 反例。

### 完备性理由

由 profile 加法，(1,1,2) 的每个非平凡切分在交换因子后只能是

$$
(1)+(1,2),\qquad (1,1)+(2).
$$

程序穷举四个 proper profiles 的全部平方零微分，分别除以完整自同构群；再把所有因子对 block-embed 到 (1,1,2)，最后用完整 96 元自同构群求目标轨道。因此 18/62 不是由同调、rank 或其他不完备不变量猜出的，而是逐轨道结论。

可复现程序与机器可读证书：

- CodexAIGC.enumerate_f2_coproduct_factorizations.py
- CodexAIGC.f2_coproduct_factorizations.json
- CodexAIGC.f2_coproduct_factorizations.zh-CN.md

这个定理只覆盖列出的五个 profiles，不能外推为一般 weighted Krull–Schmidt。

## 6. DG-isomorphism 与 quasi-isomorphism

### 命题 6.1：free product 降到 quasi-isomorphism 类

在域上，connected augmented DG algebras 的 free product 保持每个变量中的 quasi-isomorphism。若 A=k⊕Ā、B=k⊕B̄，则作为复形，A *_k B 是 k 与所有 alternating reduced tensor words 的直和：

$$
A *_k B\cong
k\oplus\bigoplus_{r\ge1}
\bigoplus_{\epsilon_i\in\{A,B\},\ \epsilon_i\ne\epsilon_{i+1}}
\bar\epsilon_1\otimes\cdots\otimes\bar\epsilon_r.
$$

若 f:A→A′、g:B→B′ 是 quasi-isomorphisms，则其增广理想上的限制也是；域上的 Künneth 定理说明每个有限 tensor word 仍是 quasi-isomorphism，而直和保持 quasi-isomorphism。故 f*g 是 quasi-isomorphism，并且自然地

$$
H(A *_k B)\cong H(A) *_k H(B)
$$

作为分次代数。所以 quasi-isomorphism 类也有一个良定义的交换幺半群。但这不是 DG-同构幺半群。

### 例 6.2：quasi-isomorphism 会删除非平凡 generator profile

令

$$
C=T(v,z),\qquad |v|=1,\ |z|=2,\qquad dv=z,\ dz=0.
$$

其 indecomposable complex 是 kv→kz 的同构，故 C 不可能 DG-同构于 profile (1) 与 (2) 对象的 coproduct：后者的 d_Q 为零，而 C 的 d_Q 秩为一。因此 C 在 DG-同构意义下是非平凡且 coproduct-不可分解的。

另一方面，C=T(kv⊕kz) 的微分完全由 contractible 线性复形 kv→kz 延拓，并按 word length 分解为

$$
C=\bigoplus_{n\ge0}(kv\oplus kz)^{\otimes n}.
$$

Künneth 定理给出正 word length 部分同调为零，所以增广 C→k 是 quasi-isomorphism。于是对任意 A，

$$
A *_k C\simeq A.
$$

这说明 profile、线性 contractible pairs、以及 DG-同构意义的“原子个数”都不是 quasi-isomorphism 不变量。该例本身不否定 quasi-isomorphism 类幺半群的 cancellation，因为 [C]=[k] 已经是单位；它说明任何 quasi-Krull–Schmidt 命题都必须先消去 contractible pairs，或在明确的 minimal-model 假设下表述。

关于 quasi-free/minimal DG algebra 的标准背景可参见 J.-L. Loday and B. Vallette, *Algebraic Operads*, §§1.5.8–1.5.10，[Springer DOI](https://doi.org/10.1007/978-3-642-30362-3)。其 minimal-model 唯一性带有书中明确的 filtration 与存在性假设；本文没有把它无条件移植到当前 cochain weighted 范畴。

## 7. 一般 weighted 反例的最小搜索方案

如果要决定一般 cancellation / unique factorization，建议按下列可证书化顺序搜索，而不是只比较同调：

1. 按 generator profile 的总维数、再按权重字典序枚举有限域 F₂ 上的平方零微分。
2. 对每个 profile 使用**完整**分次 triangular automorphism group 求精确轨道和 canonical representative。
3. 对每个非平凡 profile 分拆 p=p₁+p₂，枚举所有已分类轨道对，做 block coproduct，再在目标完整群下归约。
4. 递归维护每个轨道的“不可分解因子多重集集合”。若集合大小大于一，即得到 unique-factorization 反例及两套显式 differential；若 [A *_k C]=[B *_k C] 且 [A]≠[B]，即得到 cancellation 反例。
5. 每个候选必须输出两套显式 conjugating automorphisms 或完整 orbit certificate，不能只输出相同 invariants。

当前 (1,1,2) 已完成上述闭环且没有反例。下一个真正新增 nonlinear mixing 的小目标可取 (1,1,1,2)；为控制 2^N 爆炸，应先按线性微分秩与 degree-one coassociative block 分层，再对剩余系数做 SAT/SMT 或分支回溯，但最终仍需完整轨道证书。

## 8. 文献边界

- Bordemann 的 Theorem 4.3 直接给出本文标准层所需的有限维 algebra decomposition theorem。
- G. M. Bergman, *Modules over coproducts of rings*, Trans. AMS 200 (1974), 1–32，[作者 PDF](https://math.berkeley.edu/~gbergman/papers/coproducts1.pdf)，是 ring coproduct/free product 的结构背景，但本文没有从中读出 weighted DG factorization 定理。
- V. Drensky and J.-T. Yu, *Cancellation conjecture for free associative algebras*, arXiv:math/0606517，[arXiv](https://arxiv.org/abs/math/0606517)，研究的是 R*K[z]≅k⟨x₁,…,x_n⟩ 是否迫使 R 自由；这是相邻但不同的 cancellation 问题，不能作为本文一般命题的证明。
- 针对 “A-infinity algebra/DG algebra + direct/free-product decomposition + Krull–Schmidt” 的检索没有找到可直接覆盖这里 nonlinear DG-isomorphism 的定理。未找到文献不是反例，因此一般 weighted 情形仍标为开放，而不是标为否定。
