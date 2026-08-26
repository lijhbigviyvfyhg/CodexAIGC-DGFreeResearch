# 定理边界：Anick 与 connected semifree associative DGA 之间实际证明了什么

## 0. 约定

以下取 `k=Q`，采用非负同调分次。`semifree finitely presented associative DGA` 指底层分次代数为有限个齐次生成元上的张量代数 `T_k(V)`，微分由有限组生成元像给出。`connected` 严格按 Rivera v3 Remark 5 的意义：`A_0=k`，而不只是 `H_0(A)=k`。

证据标签：

- **PRIMARY-A**：合法取得并直接核读论文原文。
- **SECONDARY-B**：可追踪的专家二手陈述，但未核原论文。
- **INDEX-C**：书目/索引重建，只作范围侧证。
- **DERIVED**：从 PRIMARY-A 的公式作出的短推论，推理在本文写全。
- **OPEN**：当前证据不足，不得升级为定理。

## 1. 可安全登记的结果

### 1.1 Anick Thm. 3.3 的当前记录（SECONDARY-B，不是主来源定理）

MathOverflow answer 487293 把下述内容明确归于 “Thm. 3.3 of Anick's paper”：在胞腔只出现于维数 2 和 4 的 CW 复形类中，不存在一个总算法判定给定 `X,Y` 的 loop spaces `ΩX,ΩY` 是否具有相同有理同伦型。可是同一答主 Nicholas Kuhn 在 comment 1270546 随后把结果改述为：对 Anick 的两个**有限**复形，不能判定它们的有理同伦群作为分次向量空间是否一致；他同时说不确定该结果是否回答原问题。answer 与 comment 的谓词并非无需证明就等价，故本包不在二者之间裁决，只把它们并列记录为相互有张力的二手说法。

当前**不能**从本包回答以下原文问题：

1. `X,Y` 的有限性在 comment 中得到二手确认，但它究竟是 Thm. 3.3 假设本身、文章前文全局约定，还是构造输出性质，尚未由主文本核实；
2. 输入是胞腔附着映射、Hopf algebra presentation、Diophantine equation，还是另一种有效编码；
3. 归约是否统一地产生一对空间，还是固定一个基准空间；
4. 原判定谓词究竟是 loop spaces 的底层有理弱同伦型、带 H-structure 的类型，还是仅“有理同伦群作为分次向量空间一致”；answer 与后续 comment 在这里不能无证明混同；
5. 构造中 2/4-cells 的附着映射能否统一转成有限 1-reduced simplicial data 或显式 Adams–Hilton 微分。

HJRW 的后续 comment 1270562 还称 Anick 构造中的 `X,Y` 总是 simply connected；OpenAlex 重建摘要用 “two finite simply-connected CW complexes” 概括文章后果，zbMATH 书评确认 Diophantine→graded Hopf algebra→loop-space invariants 的主题。这些相互侧证提升了“有限、单连通”范围的二手可信度，却仍不能替代上述五点的主文本核验。

### 1.2 有限 1-reduced 输入的 connected cobar 引理（DERIVED，条件性）

**引理。** 若 `S` 是一个有限 simplicial set，`S_0={x}` 且没有非退化 1-simplex，则

`A(S)=Ω Q_Δ(S;k)`

是一个可由 `S` 有效写出的、非负分次、严格 connected、有限生成的 semifree associative DGA；并且它作为 DGA 与 `S_*(Ω^M_x |S|;k)` 弱等价/以准同构 zig-zag 相连。

**核验。**

1. Rivera–Zeinalian Theorem 7.1（PDF p.16；提取文本 841–843）给出 `Λ(S)(x,x)≅ΩQ_Δ(S)`；Corollary 9.2（PDF p.22；文本 1191–1193）把相应 cobar DGA 与 Moore loop chains 联系起来；Remark 9.3（PDF p.22；文本 1201–1207）明确说明在 `S_0={x}` 且 `S_1` 只有退化 1-simplex时，`ΩQ_Δ(S)` 与 `S_*(Ω^M_x|S|;k)` 弱等价。
2. cobar 的底层代数是 `T(s^{-1}\bar Q_Δ(S))`。有限 `S` 只有有限多个非退化 simplex，所以生成元有限。
3. 非退化 `n`-simplex 产生次数 `n-1` 的生成元。因没有非退化 1-simplex，所有生成元次数至少 1，故 `A(S)_0=k` 且分次非负。
4. Rivera v3 p.1、提取文本 28–45 给出 cobar differential 的显式线性（边界）与二次（Alexander–Whitney coproduct）公式；对有限有理 simplicial data，这是一个有限算法。

这条引理只以“已经拿到有限 1-reduced simplicial set”为输入。它**没有**自动证明 Anick 的输入能统一转成这种 `S`。

### 1.3 Rivera 的一般不可判定定理不落在 connected 子类（PRIMARY-A）

Rivera v3 Theorem 2（PDF p.1；文本 59–60）证明：对 Turing-computable 环，一般 semifree finitely presentable associative DGA 的 quasi-isomorphism 判定不可判定；Remark 1 把同一构造推广到 derived Morita equivalence。

但其有效构造从有限群表示得到单顶点 simplicial set `K_P`（文本 61–75）。每个非退化 1-simplex在 cobar 中下降为次数 0 生成元（文本 28–45 的 `s^{-1}` 公式），所以 `A_0` 含自由关联代数，而非仅为 `R`。这正是该证明不能覆盖 strict connected 子类的原因。

Manolescu–Rozenblyum 的另一构造同样明确使用 degree-0 generators `x_i`，并写出 `A_0=R⟨x_1,…,x_n⟩`（其提取文本 116–121），故也不填补该缺口。

## 2. 三处必须补齐的桥接缺口

### Gap E：有效输入/有限模型桥（effective finite-model gap）

需要一个统一算法，把 **Anick Thm. 3.3 的实际有限输入编码** 转成有限 1-reduced `S_X,S_Y`，或直接转成有限 `T(V)` 型 Adams–Hilton DGAs，并证明微分系数可计算、输出规模有限、`A_0=k`。有限 CW 复形“存在某个模型”的抽象事实不够；不可判定归约需要在输入字符串上终止的构造。由于 Anick 原文未取得，当前无法审计其附着映射及有效性。

### Gap R：关系反射的 iff 桥（relation/reflection gap）

Adams/cobar 只告诉我们每个合适 `X` 有一个 associative DGA model `C_*(ΩX;k)`。先把 Anick 原文中的实际 yes/no 谓词记为 `P_Anick(X,Y)`；它目前甚至不能由二手材料唯一确定。要把该判定问题 many-one 归约到 DGA quasi-isomorphism，必须在 Anick 输出族上证明

`P_Anick(X,Y)  ⇔  A_X ≃_{qi} A_Y`。

当前引用没有给出这个 iff。即使先采用 answer 中较强的“loop spaces 作为**底层空间**具有同一有理同伦型”，右边的 associative multiplication 仍记住 Pontryagin product / Samelson bracket，忘掉 multiplication 会丢信息；若采用 comment 中较弱的“有理同伦群分次向量空间一致”，缺口只会更大。因此两种二手读法都不能无条件推出 associative chain DGAs quasi-isomorphic。

一个检错例说明该逻辑危险：`ΩS^2` 的底层有理空间型是 `K(Q,1)×K(Q,2)`；前者的 Pontryagin homology 是单个次数 1 生成元的张量代数（其平方非零），而后者取标准交换 H-space 乘法时，次数 1 类的平方为零。因此底层空间有理等价不强迫 associative chain DGAs 准同构。这个例子不涉及 Anick 特殊族；它说明必须从原证明另外提取/证明特殊族上的 iff，不能把 Adams 定理本身误当作 iff。

反方向也不能只凭一句 “chains determine homotopy type” 跳过：需要在所选模型范畴及有限/单连通假设下给出一个可引用的反射定理。即使某一方向可由 Milnor–Moore、bar/cobar 或 rational H-space 理论证明，不具备两方向仍不足以作判定归约。

### Gap M：derived Morita 反射桥（Morita gap）

derived Morita equivalence 比 quasi-isomorphism 弱。要把同一空间问题归约到 Morita 判定，还需对上面尚待主文本确定的谓词证明 Anick 输出族上的

`P_Anick(X,Y)  ⇔  A_X ≃_{Morita} A_Y`

或找到一个 Morita invariant 恰好反射 Anick 的 yes/no 实例。Rivera 的一般证明用 `HH_0`/free-loop components 反射群是否平凡；对 Anick 的 simply connected 2/4-cell 族，本包没有相应 invariant。不能从“quasi-isomorphic ⇒ Morita equivalent”反推出 Morita 算法能判定 quasi-isomorphism。

## 3. 为什么 Rivera v3 引用 Anick 后仍称 connected 问题 open

Rivera v3 Remark 5（PDF p.2；提取文本 111–115）逐字可定位地说：对 `A_0=R=B_0`、非负分次、semifree finitely presented associative DGAs，quasi-isomorphism / derived Morita equivalence 的算法判定问题 “remain open”，随后才写 “See [1] for related results”，而 `[1]` 正是 Anick 1985。

这与前文完全一致：

1. Rivera 已证明的归约靠 `π_1` 与 degree-0 cobar generators，connected 条件正好排除它；
2. Anick 被二手来源描述为提供相关的空间级不可判定现象，但本包未由主文本确定其精确谓词，也未发现 Gap E、Gap R、Gap M 所需的桥；
3. 因此 `[A85]` 是“related results”，不是 Rivera connected open question 的已知解。

## 4. 最强可安全登记条目

> **OPEN-ANICK-CONNECTED-BRIDGE (2026-08-26).** 专家二手 answer 把 Anick 1985 Thm. 3.3 描述为 2/4-cell CW complexes 的 loop-space rational-homotopy-type 不可判定性；同一答主后续 comment 又把谓词改述为有限复形的有理同伦群作为分次向量空间是否一致，并明确保留疑问。有限 1-reduced simplicial sets 的 cobar 确实有效地产生 strict-connected finite semifree associative DGAs，并模拟 Moore loop chains。然而，尚未从主文本核实 Anick 的精确谓词与有效有限模型，也未证明该谓词与 associative-DGA quasi-isomorphism 或 derived Morita equivalence 在其输出族上 iff 对应。因此不得据此宣告 connected 问题不可判定；Rivera 2607.09667v3 Remark 5 仍将其列为 open。

建议后续只有在合法取得 Anick 全文后才解冻，并按顺序审计：Definitions/input encoding → Thm. 3.3 statement → construction lemmas → effective bounds → rational-homotopy equivalence notion → 特殊族的 multiplication rigidity/iff。
