# 相关一手文献阅读札记（目标论文之外 14 篇）

评级采用“相关度/可靠支撑度”五分制；“已读”表示已检查与本项目直接相关的页/节并记录具体结论，不表示逐字通读全文。PDF 均在 `CodexAIGC.papers/`，逐篇版面文本在本目录同名 `.layout.txt`。

## 1. 二维结合代数：直接校准源

**Derek Bodin, Chris DeCleene, William Hager, Carolyn Otto, Michael Penkava, Mitch Phillipson, Ryan Steinbach, Eric Weber, *The Moduli Space of Complex Two Dimensional Associative Algebras*, arXiv:0903.5004v1 (2009), `math.RA`.** [arXiv](https://arxiv.org/abs/0903.5004v1) — 相关度 5/5，支撑度 5/5。阅读第 1–7 页：第 2 页把结构明确写成 `m:V⊗V→V`，把等价关系写成 `g^{-1}m(g⊗g)`；第 3–5 页经奇偶反转把结合律表示为张量煤代数上二次 coderivation 的平方为零；第 5–7 页给出六个非等价的**非零**二维复结合乘法 `d_1,...,d_6` 及乘法表，其中只有部分交换或有幺。零乘法需另加一类。它与目标论文标准全 1 次情形是直接相同的结构常数问题，因而提供最强外部一致性检查：目标论文的 11 个离散代表和参数族必须最终压缩/对应到这六个非零类，否则至少有一侧的分类或等价关系处理需要修正。

## 2. 三维结合代数：复数域的完整模空间

**Alice Fialowski, Michael Penkava, *The Moduli Space of 3-Dimensional Associative Algebras*, arXiv:0807.3178v1 (2008), `math.RT`.** [arXiv](https://arxiv.org/abs/0807.3178v1) — 相关度 4/5，支撑度 5/5。阅读第 1–5、11–14 页：第 3–4 页把结合代数结构视为 `C^2(V)` 中满足 `[d,d]=0` 的 codifferential，并证明 `GL(V)` 作用正是代数同构；第 2、12–13 页给出三维复结合代数模空间的 22 个 strata（21 个点与一个 `P^1/Σ_2` 参数族）及 22 类表，第 11 页说明三维无简单复结合代数，故可由二维理想的扩张构造。该文适合标准三生成元 DG free algebra 的交叉校准，也展示了“列参数族时必须同时给出参数置换等价，例如 `(x:y)∼(y:x)`”这一目标论文所缺的步骤。零乘法是否计入作者的 strata 计数应在使用精确总数时按其约定另核。

## 3. 任意域/有限域的小维幂零结合代数

**Willem A. de Graaf, *Classification of Nilpotent Associative Algebras of Small Dimension*, arXiv:1009.5339v2 (2017), `math.RA`.** [arXiv](https://arxiv.org/abs/1009.5339v2) — 相关度 5/5（对 `F_2`），支撑度 5/5。阅读摘要、第 5 节第 7 页及中心扩张方法相关段落：作者在任意域上用中心扩张分类至多四维幂零结合代数；三维列表为 `A_{3,1},A_{3,2},A_{3,3}^δ,A_{3,4}^δ,A_{3,5},A_{3,6}`（参数带明确等价），并在第 7 页明确给出有限域计数：`F_q` 上 `q` 奇时 `q+6` 类、`q` 偶时 `q+5` 类。因此 `F_2` 上仅三维**幂零**结合代数就有 7 类。该结果不是所有三维 `F_2` 结合代数的完整分类，但可作为枚举器的强回归测试集和中心扩张式分类模板。

## 4. 有限秩交换代数的模空间（相邻但有幺）

**Bjorn Poonen, *The Moduli Space of Commutative Algebras of Finite Rank*, arXiv:math/0608491v2 (2007), `math.AG`.** [arXiv](https://arxiv.org/abs/math/0608491v2) — 相关度 3/5，支撑度 5/5。阅读第 1–5 页：本文明确默认交换、结合、**有幺**，以有序基刚化模问题，Proposition 1.1 用结构常数的交换律、结合律、单位方程把 `B_n` 实现为整数上的有限型仿射概形；第 2 节说明同构类是 `GL_n` 轨道、Aut 是稳定子；第 5 页给出 `n≤3` 的低秩模空间。它提供“结构常数方程 + `GL_n` 商”的几何框架，但不能直接作为本项目一般 DG 对应的文献依据，因为本项目自然出现的是一般非交换、非幺结合代数；只有对称微分子空间才进入交换变体。

## 5. A∞ 与张量煤代数：非标准权重的核心语言

**Bernhard Keller, *Introduction to A-infinity Algebras and Modules*, arXiv:math/9910179v2 (2001), `math.RA`.** [arXiv](https://arxiv.org/abs/math/9910179v2) — 相关度 5/5，支撑度 5/5。阅读第 6–12 页：第 6 页写出 Stasheff 恒等式并说明只保留 `m_2` 就是普通结合代数；第 11–12 页的 bar construction 证明，约化张量煤代数 `T(SA)` 上的次数 1 coderivation 由所有 Taylor 分量 `b_n:(SA)^⊗n→SA` 唯一决定，而且 `b^2=0` 等价于 A∞ 恒等式，DG 煤代数同态等价于 A∞ 态射。对权重 `(1,1,2)`，自由代数微分对偶后不再只有二元乘法：由于允许线性、二次、三次张量长度分量，应自然得到截断的 `m_1,m_2,m_3` 结构；非线性分次生成元变换还会对应非严格 A∞ 同构。

## 6. Bar–cobar、自由底层 DG 代数与 Hochschild bialgebra

**Bernhard Keller, *A-infinity Algebras, Modules and Functor Categories*, arXiv:math/0510508v3 (2006), `math.RT`.** [arXiv](https://arxiv.org/abs/math/0510508v3) — 相关度 4/5，支撑度 5/5。阅读第 11–14、25–26 页：第 12–13 页定义 cocomplete 张量煤代数、twisting cochain，并给出 `BA=T^c(SA)`、`ΩC=T(S^{-1}\bar C)` 以及 `Ω⊣B`；Theorem 4.3 说明 cofibrant DG algebra 的底层分次代数是自由的，但反向不总成立。第 14 页再次给出非幺 A∞ 代数与 augmented A∞ 代数的对应。第 25–26 页由 A∞ functor category 的复合在 Hochschild 复形的 bar construction 上构造 bialgebra。注意：这里的 bialgebra 是 Hochschild-bar 对象上的结构，不等同于“DG 代数范畴的 coproduct = free product”；本项目必须把这两个 coproduct 含义分开。

## 7. Infinity 代数的变形论与可计算轨道

**Alice Fialowski, Michael Penkava, *Deformation Theory of Infinity Algebras*, arXiv:math/0101097v1 (2001), `math.RT`.** [arXiv](https://arxiv.org/abs/math/0101097v1) — 相关度 4/5，支撑度 5/5。阅读第 1–7 页：第 2 页说明普通结合代数是张量煤代数上的二次平方零 coderivation，更一般 codifferential 给 A∞ 代数；第 6–7 页给出 tensor coalgebra 的 deconcatenation coproduct、coderivation 展开及 `[d,d]=0` 的逐 arity 公式，并指出二次情形恰为结合律。其后以 coderivation 的分次 Lie 代数控制无穷代数变形。它为 `(1,1,2)` 参数空间提供标准 Maurer–Cartan/轨道语言，也提示分类不宜继续发明新的 crisscross 记号。

## 8. Adams 分次与高阶乘法编码关系

**D.-M. Lu, J. H. Palmieri, Q.-S. Wu, J. J. Zhang, *A-infinity Structure on Ext-algebras*, arXiv:math/0606144v1 (2006), `math.KT`.** [arXiv](https://arxiv.org/abs/math/0606144v1) — 相关度 4/5，支撑度 5/5。阅读第 1–5 页：Theorem A 允许生成元不全在同一内次数，说明 connected graded locally finite 代数的关系系数由 Ext 上 `m_n|(Ext^1)^⊗n` 的系数恢复；第 4 页明确区分 A∞ 上同调次数与 Adams 分次，并要求所有 `m_n` 保持 Adams 次数。虽然论文方向是“关系代数 → Ext 的 A∞ 结构”而非本项目的自由 DG 微分对偶，但它提供了处理非标准权重、双分次和 `m_2,m_3` 同时出现的成熟记号。

## 9. 曲率情形的 bar–cobar 扩展

**Volodymyr Lyubashenko, *Bar and Cobar Constructions for Curved Algebras and Coalgebras*, arXiv:1311.7681v1 (2013), `math.KT`.** [arXiv](https://arxiv.org/abs/1311.7681v1) — 相关度 3/5，支撑度 5/5。阅读第 1–2、10–13、18–20 页：作者在分次交换基环上构造曲代数与曲增广煤代数之间的 Bar/Cobar 函子；第 10 页明确 `Cobar C` 的底层代数是移位约化煤模上的张量代数，微分是由煤结构分量延拓出的次数 1 derivation；第 19–20 页给出相应 adjunction。对当前 connected、无曲率问题，Keller 的非曲率框架更直接；本篇价值在于提醒若以后允许常数项/曲率，普通 A∞ 模型要升级为 curved A∞。

## 10. 有限维代数的不可分解理想分解

**Martin Bordemann, *Nondegenerate Invariant Bilinear Forms on Nonassociative Algebras* (1997).** [原始 PDF](https://www.maths.tcd.ie/EMIS/journals/AMUC/_vol-66/_no_2/_bordema/bordeman.pdf) — 相关度 4/5，支撑度 5/5。核读 Appendix A 第 194–195 页，尤其 Theorem 4.3：任意域上的有限维代数即使不要求结合、交换或有幺，其不可分解理想直和分解仍在置换与投影诱导同构意义下唯一。对标准全 degree-1 DG 层，有限对偶把 DG coproduct 变成有限维非幺结合代数的直积，因此该定理给出同构类 coproduct 幺半群的 Krull–Schmidt 唯一分解与 cancellation。该论证不自动延伸到一般 weighted 层，因为三角生成元变换没有被普通理想直积模型捕获。

## 11. 实际 Hochschild cochain 微分的端点约定

**Xiaojun Chen, Alimjon Eshmatov, Farkhod Eshmatov, Song Yang, *The derived non-commutative Poisson bracket on Koszul Calabi-Yau algebras*, arXiv:1504.02885v2.** [arXiv](https://arxiv.org/abs/1504.02885v2) — 相关度 4/5，支撑度 4/5。核读 Definition 8.1 及相邻页：论文明确写出 `C^n(A;M)=Hom(A^⊗n,M)`，其 coboundary 由左端作用、内部相邻乘法及右端作用组成。这与 `(1,1,2)` minimal 层的 `a⊗t+Q_3(t)+t⊗b` 精确同型。本文的 `B` 不要求有幺，因此项目中仍需把该实际复形单独定义；它可识别为 `B^+=k⊕B` 的 normalized Hochschild 复形，但不能含混写成未指定幺化方式的非幺 enveloping-algebra Ext。

## 12. (m_3) 的 Hochschild 类与受限 A∞ 解释

**Fernando Muro, *Enhanced finite triangulated categories*, arXiv:1810.10068v4.** [arXiv](https://arxiv.org/abs/1810.10068v4) — 相关度 3/5，支撑度 4/5。核读第 8 节 Definition 8.3 及相邻页：minimal A∞ 结构中的 `m_3` 是 Hochschild cocycle，其类称为 universal Massey product。对本项目只使用这一局部结构：把 `B` 放在次数 0、`ke` 放在次数 `-1`，`m_3` 仅支撑在 `B^⊗3→ke`；结合律、character 条件和 `δm_3=0` 分别是相关 Stasheff 恒等式，更高复合因支持条件消失。论文其余 Morita/有限三角范畴结论并不参与 DG 同构分类。

## 13. rank-one 零微分 DG polynomial algebra 的 Calabi--Yau 校准

**X.-F. Mao, X.-D. Gao, Y.-N. Yang, J.-H. Chen, *DG polynomial algebras and their homological properties*, arXiv:1711.01156v1 (2017).** [arXiv](https://arxiv.org/abs/1711.01156v1) — 相关度 5/5，支撑度 5/5。当前仅做围绕目标论文 Remark 6.3 的定向核读，尚未宣称全文已读：核对第 16 页 Theorem 6.4、第 19 页证明结尾与 Corollary 6.5，以及文中的 graded opposite 约定。Theorem 6.4 判定上同调为 `m` 个 central degree-one cocycles 生成的 polynomial algebra时，当且仅当 `m` 为奇数，DG algebra 为 0-Calabi--Yau；Corollary 6.5 将其用于零微分 DG polynomial algebra。单生成元时 `k<x>=k[x]`，故 `T_k(x), |x|=1,d=0` 是 0-Calabi--Yau。这与本项目的显式 `A^e` 半自由分解完全一致，并直接反驳 arXiv:1805.02001v1 Remark 6.3 的 rank-one 表述。详细阅读边界见 `CodexAIGC.1711.01156v1.targeted_reading.zh-CN.md`。

## 14. 自由结合代数的 rank-two 自由积 cancellation

**Vesselin Drensky, Jie-Tai Yu, *Cancellation conjecture for free associative algebras*, arXiv:math/0606517v1 (2006；Proc. AMS 2008).** [arXiv](https://arxiv.org/abs/math/0606517v1) — 相关度 4/5，支撑度 5/5。全文 4/4 页阅读。Theorem 1.3 在任意域上证明：若含幺代数 \(R\) 满足 \(R*K[z]\cong K\langle x,y\rangle\)，则 \(R\cong K[x]\)。证明先把 \(R\) 嵌入二生成自由代数，再用 Bergman centralizer theorem 把它压入 \(K[u]\)，最后按 \(z\)-次数分解 \(u=u_0+u_1\) 并令 \(z=0\)，得到 \(R=K[u_0]\)。这说明底层自由积 cancellation 即使在 rank two 也需要实质性论证；但它没有 differential、weight support 或 triangular DG automorphism，不能直接解决 Q002。逐页笔记见 `CodexAIGC.math.0606517v1.page_by_page.zh-CN.md`。

## 首轮文献地图结论

1. **标准全 1 次情形的正确邻接对象是有限维结合非幺代数。** Bodin/Fialowski–Penkava 的 coderivation 表述与目标论文第 2–3 节是同一套方程；交换性只对应结构矩阵全部对称的闭子问题。
2. **非标准权重自然把普通结合代数升级为带内分次的有限维 A∞ 结构。** Keller 与 Fialowski–Penkava 给出精确的煤代数/平方零 coderivation 语言；`(1,1,2)` 只会出现 arity 1、2、3，但同构通常含 arity 2 分量。
3. **`F_2` 的低维分类必须单独计算。** 目标论文假设特征 0；de Graaf 给出的 `F_2` 三维幂零 7 类是很好的独立校验，但不是全部三维结合代数。
4. **“coproduct”需要先消歧。** DG 结合代数范畴的 coproduct 是 free product；bar construction 自带的是 deconcatenation coalgebra coproduct；Keller 的 Hochschild bialgebra 又是第三种结构。三者不可混写。
5. **标准层的 coproduct 具有唯一分解。** Bordemann 的一般有限维代数分解定理经有限对偶给出 Krull–Schmidt 与 cancellation；weighted 层仍是独立问题。
6. **minimal 层的 (HH^3) 必须注明约定。** 实际复形是 `Hom(B^⊗n, _χL k_χR)`，等同于幺化后的 normalized 复形；三维普通扩张 `E` 之外还必须保留这个复形中的 cubic 类。
7. **一般 weighted DG cancellation 不能由底层自由代数直接读出。** Drensky--Yu 的 rank-two 定理只识别未知底层因子；本项目的底层因子本来就是 tensor algebras，真正障碍是 differential-invariant free factors 及非线性三角换基。
