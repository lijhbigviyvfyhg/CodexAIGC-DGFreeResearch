# Semifree DG algebra 可判定性边界

## 0. 研究问题与约定

本报告只回答一个窄问题：2026 年关于一般 semifree 非交换 DGA 的不可判定性结果，是否已经否定本项目对 connected、有限正权重 DG 自由代数做 strict graded DG-isomorphism 分类的计划？

本文采用以下区分。

- semifree DGA：底层分次代数是有限个齐次生成元上的含幺自由结合代数。
- strict graded DG isomorphism：保持分次、乘法、单位和微分的普通代数同构；不允许先加稳定化对。
- tame/stable tame：由 elementary triangular automorphisms 生成；stable tame 还允许加入 contractible generator pairs。
- connected positive cochain 类：\(A^0=k\)，生成元次数严格为正，微分次数为 \(+1\)。

Manolescu–Rozenblyum 与 Rivera 使用同调分次，微分次数为 \(-1\)。改变分次符号不会消除他们构造中的次数 \(0\) 生成元，因此其归约仍不属于本项目的 connected positive cochain 类。

## 1. 已核验结论

### D1. 一般 semifree DGA 的三个弱/稳定等价问题不可判定

**评级：重要性 5/5；与本项目直接相关度 3/5；状态：文献定理。**

Manolescu–Rozenblyum 证明：在非零、含幺、Turing 可计算交换底环上，stable tame isomorphism、quasi-isomorphism 与 derived Morita equivalence 均不可判定；其群归约还给出 tame isomorphism 和 augmented 版本的不可判定性。[arXiv:2605.08122v1](https://arxiv.org/abs/2605.08122)

两条构造都依赖次数 \(0\) 生成元。第一条有
\[
\partial r_j=f_j(x_1,\ldots,x_n),\qquad \partial r_j=1
\]
这类常数边界；第二条有
\[
\partial z_x=x-1.
\]
因此这一定理不能直接限制 connected positive 类。

### D2. Connected 非负同调分次的 quasi-isomorphism/Morita 判定仍被原作者明确列为开放

**评级：重要性 5/5；与本项目直接相关度 4/5；状态：文献明确开放。**

Rivera 的 cobar 归约再次证明一般 semifree 有限表示 DGA 的 quasi-isomorphism 与 derived Morita equivalence 不可判定，但备注 (5) 明确询问：若要求 \(A_0=R\) 且非负同调分次，问题是否可判定？[arXiv:2607.09667v3](https://arxiv.org/abs/2607.09667)

这里必须保留分次方向：Rivera 问的是 nonnegative **homological** 类；改号后它对应 nonpositive cochain 类，并不等同于本项目的 positive cochain 类。它仍然提供了一个有力的边界证据：不能把 2605.08122 的标题级结论外推为“任一 connected 正分次问题已不可判定”。

### D3. 有限域上、有限正权重生成元的 strict graded DG-isomorphism 是可判定的

**评级：重要性 5/5；与本项目直接相关度 5/5；状态：本项目证明。**

**命题。** 设 \(k=\mathbb F_q\) 为有限域。给定两个由有限个严格正次数生成元生成的 connected DG tensor algebras，且微分由有限系数表给出，则 strict degree-preserving DG-isomorphism 是否存在是可判定的。

**证明。** 令 \(A=T(V)\)、\(B=T(W)\)。首先计算 indecomposables
\[
Q(A)=A_+/(A_+)^2,\qquad Q(B)=B_+/(B_+)^2.
\]
若其分次维数不同，则不存在分次代数同构。若相同，对每个生成元次数 \(n\)，\(B^n\) 是有限维 \(k\)-空间，因为所有生成元权重为正，权重 \(n\) 的自由词只有有限多个。故所有保持次数的生成元像只有有限多个选择。

保留其中在 \(Q\) 上诱导分次线性同构的映射。这里需要说明为什么这足以保证自由代数同构。写 \(V=\bigoplus_nV_n\)、\(W=\bigoplus_nW_n\)。任一候选映射在 \(v\in V_n\) 上唯一写成
\[
\phi(v)=L_n(v)+P_n(v),
\]
其中 \(L_n:V_n\to W_n\) 是长度一部分，而 \(P_n(v)\) 是可分解词。由于所有字母权重严格为正，总权重为 \(n\) 的长度至少二的词只含权重小于 \(n\) 的字母，故 \(P_n(v)\in T(W_{<n})\)。在 \(Q\) 上可逆恰好等价于每个 \(L_n\) 可逆。递归假设逆映射 \(\psi\) 已在 \(T(W_{<n})\) 上构造；对 \(w\in W_n\)，令 \(v=L_n^{-1}(w)\) 并定义
\[
\psi(w)=v-\psi(P_n(v)).
\]
直接归纳得到 \(\psi\phi(v)=v\) 与 \(\phi\psi(w)=w\)。因此候选映射确为 triangular 自由代数同构；严格正权重正是这一步成立的关键。最后只需在有限个生成元上检查
\[
d_B\phi=\phi d_A.
\]
有限枚举必停机，故判定问题可判定。证毕。

这比“固定 profile 可枚举”稍强：有限域上，任意给定的两个有限正 profile 都可判定 strict isomorphism。它不处理 stable tame、quasi-isomorphism 或 derived Morita equivalence，因为这些关系允许无界稳定化或任意 zigzag。

### D4. Stable tame 与 strict isomorphism 不可混同

**评级：重要性 4/5；与本项目直接相关度 5/5；状态：文献例证。**

Dimitroglou Rizell 给出两个 acyclic semifree DGA：它们生成元次数相同、stable-tame equivalent，但并不 strict DGA-isomorphic。该文还证明，在带 action filtration 的情形，homology 到 characteristic algebra 的自然映射为单射。[arXiv:1512.03570v1](https://arxiv.org/abs/1512.03570)

因此“stable tame 不可判定”本身既不推出也不等于“strict isomorphism 不可判定”。本项目的 coproduct/cancellation 目前都是 strict DG-isomorphism monoid 中的结论。

### D5. Cobar 文献解释了群归约，但没有自动跨过 connected 缺口

**评级：重要性 4/5；与本项目直接相关度 4/5；状态：文献链。**

Rivera–Zeinalian 把非单连通 Adams cobar 定理推广到任意 pointed connected space：适当链 coalgebra 的 cobar DGA 与 based loop-space chains quasi-isomorphic。[arXiv:1612.04801v5](https://arxiv.org/abs/1612.04801) Rivera 后来给出更短证明。[arXiv:1910.08455v4](https://arxiv.org/abs/1910.08455)

这解释了 2607.09667 的有效群编码。可是该编码仍从单顶点但含非退化 \(1\)-simplices 的模型产生次数 \(0\) cobar 生成元。Rivera 所问的 connected nonnegative homological 判定问题仍需新的归约或新的正面算法；本项目的 positive cochain 问题是另一方向，本文也没有宣称它已由 Rivera 的开放问题覆盖。

## 2. 与 Anick 1985 的关系

Anick 的 [Annals 官方页面](https://annals.math.princeton.edu/1985/122-1/p04)只核验了题名、作者、卷期页码与 DOI，并明确标为“no abstract available”。“对有限 simply-connected CW complexes，判定其 loop spaces 是否有相同 rational homotopy type 不可判定”这一具体陈述，本轮只见于明确标作二手的数据库摘要/引述；Rivera 2026 的备注 (5) 仅把 Anick 列为 related result，并未在正文重述该定理。因此本报告把这条具体定理内容标为**尚未由原文核验**，不把它当作已验证前提。

这是最值得继续追踪的相邻结果，但本轮未取得可审计全文，不能据二手摘要把它直接翻译成 connected semifree associative DGA 的 quasi-isomorphism 不可判定性。Rivera 2026 在引用 Anick 后仍把其 nonnegative homological connected 问题列为开放，说明至少需要明确核对：

1. Anick 的输入模型能否算法地产生有限表示、connected semifree associative DGA；
2. loop-space rational homotopy type 的等价是否等同于这些 DGA 的 associative quasi-isomorphism；
3. 是否保持本项目的 cochain-positive 方向与有限生成元约束。

在这三步完成前，Anick 只能登记为高优先级文献缺口，不能登记为本项目的负定理。

## 3. 对研究路线的影响

1. \(F_2\) 与一般有限域的 strict 分类、轨道枚举、coproduct 和 cancellation 搜索仍完全合理；D3 给出统一停机性保证。
2. 不应试图对“所有 semifree DGA 的 stable tame/quasi/Morita”建立完整算法；2605.08122 已排除这种目标。
3. Q002 的 strict coproduct cancellation 与 stable tame stabilization 是两个不同问题，数据库中必须分开。
4. 高优先级下一步是取得并逐页审计 Anick 1985，而不是从二手摘要作结论。
5. Rivera 式 connected nonnegative homological quasi-isomorphism/Morita 的算法边界，以及本项目 positive cochain 方向的相应边界，都可作为独立长期问题；二者不可直接等同，也都不阻挡 finite-field strict isomorphism census。

## 4. 证据与限制

- 已全文阅读并逐页记录：2605.08122v1、2607.09667v3、1512.03570v1。
- 已下载但本轮未全文阅读：1612.04801v5、1910.08455v4。
- Anick 1985 仅核验官方元数据；官方页面没有摘要。具体定理内容只见于二手摘要/引述，尚未由原文核验；作者上传 PDF 的自动下载被 HTTP 403 阻挡。
- Rivera 2607.09667v3 的证明把比较对象写为 \(\bigvee^{k(P)}S^2\)，其中 \(k(P)=\#\text{relations}-\#\text{generators}\)，但正文没有先说明 \(k(P)\ge 0\)。这是可局部修补的呈现缺口：算法开始时加入足够多个空关系（trivial relators），群不变而 \(k(P)\) 变为非负；本报告不把这一小缺口误作 connected 情形的结论。
- 三份 arXiv source 下载是实际 tar+gzip 源包；1612.04801v5 与 1910.08455v4 的下载则是 gzip 压缩的单个 TeX 文件，虽保留历史文件名 `.tar.gz`，但不应交给 tar 解包。
- `CodexAIGC.*.layout.txt` 是原始 `pdftotext -layout` 取出物。1512.03570v1 中的八个 U+0003 是可重放的 Poppler 提取标记；验证器将其作为隔离的原始布局控制符逐个计数，正文、JSON 与逐页摘要仍禁止该控制符。
- 本报告未审计 Manolescu–Rozenblyum 每个引用定理在任意交换底环上的最强形式；这里仅使用其公开预印本的主定理和构造中可直接看见的次数边界。

## 5. AI 辅助披露

本报告由 Codex 辅助完成检索、下载、文本抽取、逐页压缩与边界推理；所有标为已核验的题名、作者、版本、页数与文献主张均回查 arXiv、期刊官方页面或已下载原文。Anick 的具体定理内容已明确降为二手、未核验线索。没有把模型生成内容当作外部文献证据。
