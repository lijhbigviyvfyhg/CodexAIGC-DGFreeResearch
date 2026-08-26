# Session 006：任意域 strict 分类闭合与可线性化 cancellation

## 1. 本轮结论

本轮把三个已冻结且独立审计全绿的隔离包集成到根研究仓库：

1. 任意特征二域的 rank-zero 分类；
2. 任意特征三域的 rank-zero 分类；
3. weighted tensor DG algebra 的可线性化子幺半群与分离 support
   Krull--Schmidt/cancellation。

由此，profile \((1,1,2)\) 的 **strict \(k\)-rational 参数分类已在任意域上
闭合**。需要继续研究的是 quotient stack 的稳定子群概形，而不是 strict
\(k\)-点轨道本身。

## 2. R040：特征不等于三的 rank-zero 六族

rank-zero zero-product block 是 \(\Gamma^3(V)\)，其中
\(\dim_kV=2\)。在特征不等于三时，twisted Delone--Faddeev 对应把 strict
轨道化为三维交换含幺 \(k\)-代数的同构类。完整不交表为：

1. \(k\oplus\mathfrak m\)，其中
   \(\dim_k\mathfrak m=2,\mathfrak m^2=0\)；
2. \(k[t]/(t^3)\)；
3. \(k\times k[\epsilon]/(\epsilon^2)\)；
4. \(k^3\)；
5. 对每个二次域扩张 \(L/k\) 的 \(k\times L\)；
6. 每个三次域扩张 \(E/k\)。

因此

\[
\#\mathcal Z_0(k)
=4+\#\operatorname{QExt}_2(k)+\#\operatorname{FExt}_3(k).
\]

特征二允许纯不可分二次扩张；三次域扩张则自动可分。证明没有假定所有
三维代数单生成，因而没有漏掉平方零局部代数或
\(\mathbb F_2^3\)。隔离包 manifest SHA256 为
\(3575c4be70638cd82df29d054a71c137971ccaede9e188f7ff107b1ea00eb190\)，
独立 P0--P3 审计全绿。

## 3. R041：任意特征三域的 Frobenius 参数表

设 \(\operatorname{char}k=3\)，\(K=k^3\)，并定义实际嵌入在 \(k\) 内的
中间域集合

\[
\mathcal I_3(k/K)
=\{L:K\subset L\subset k,\ [L:K]=3\}.
\]

固定每个 \(L\) 的一个 \(t_L\in L\setminus K\) 后，rank-zero strict
轨道集合为

\[
\{0,m,r_0,r_1\}
\sqcup k^\times/(k^\times)^2
\sqcup
\coprod_{L\in\mathcal I_3(k/K)}k^2.
\]

最后一层由实际嵌入中间域 \(L\subset k\) 索引，而不是只由抽象
\(K\)-同构类索引。若 \(k\) perfect，则 \(\mathcal I_3(k/K)\) 为空，
退化为既有的 \(4+|k^\times/(k^\times)^2|\)。

最终 manifest SHA256 为
\(7a34d4360dd81b18bcf8411bcfd03e6807d3840574eb5737cee9f5823795f35f\)。
P3 曾发现说明层/TeX 转义缺陷；修复后重新执行验证与编码扫描，最终审计
P0--P3 均为零问题。

## 4. R042：可线性化子幺半群与 separated support

对 connected augmented tensor DG algebra，令

\[
Q(A)=A_+/(A_+)^2.
\]

若 strict 同构类存在纯线性 presentation \(d(V)\subseteq V\)，则
\(Q(A)\) 是有限维正分次复形。严格同构诱导 \(Q\) 上的复形同构，反向的
复形同构由 tensor universal property 唯一延拓。coproduct 满足

\[
Q(B*_kC)=Q(B)\oplus Q(C).
\]

所以可线性化 strict 同构类构成一个自由交换 coproduct 子幺半群，其原子是
sphere blocks \(S_n\) 与相邻两项 contractible disk blocks \(D_n\)。
该子幺半群在任意域上满足 Krull--Schmidt 与 cancellation。

若有限 support \(S\subset\mathbb Z_{>0}\) 满足

\[
(S\cup(S+1))\cap\Sigma_{\ge2}(S)=\varnothing,
\]

则 differential、graded algebra morphism 与所有 ambient coproduct
因子都自动线性，因此结论提升到整个 weighted tensor DG 范畴中的 ambient
Krull--Schmidt/cancellation。特别地，对每个 \(m\ge2\)，support 包含于
\([m,2m-2]\) 的所有 profiles 都属于这个无限族。

两个独立 verifier 均通过，有限回归计数为
\(499/207/61\) 与 \(318/443/0\)，共同 mathematical payload 哈希前缀为
\(e84efb5f\)。最终 manifest SHA256 为
\(dc871121d34ab9331037b5faae042fac023c4860fb2dc05370334727ad02cfa0\)。

这里的量词边界必须保留：一般 profile 的可线性化对象可以有 nonlinear
triangular automorphism；子幺半群 theorem 只比较可线性化 operands。
只有 separated-support theorem 额外证明 ambient factor closure。首个边界
例子 \(dz=x^2\) 说明自动线性 sharp，但不是 cancellation 反例。

## 5. R043：任意域 \((1,1,2)\) strict 分类的最终拼接

组合 R013/R033/R035/R036/R038/R040/R041，任意域上的 strict 分类分成：

\[
\{\text{two nonminimal forms}\}
\sqcup\mathcal N(k)
\sqcup\mathcal Z_2(k)
\sqcup\mathcal Z_1(k)
\sqcup\mathcal Z_0(k).
\]

- R013 给出两个 nonminimal normal forms；
- R038 给出全部 nonzero minimal blocks；
- R033 给出 \(\mathcal Z_2(k)\simeq k^4\)；
- R035/R036 分别给出 rank-one 的特征不等于三/等于三表；
- R040/R041 给出 rank-zero 的两种特征分支。

这些分支由 linear part、zero/nonzero product 与
\(\operatorname{rank}W\) 分隔，既不重叠也不遗漏。因此 Q004 的 strict
\(k\)-point 问题已解决。

## 6. Strict points 与 quotient stack

本轮所有“完整分类”都只指 \(G(k)\) 对 \(X(k)\) 的严格轨道。它们不把参数集
宣称为 affine GIT quotient 的点，也不把它当作 quotient stack。

在特征二的纯不可分代数上，\(\operatorname{Aut}_{k\text{-alg}}(A)\) 可有
非光滑、几何非约化方向。在特征三的非有理 \(Q\) 层，即使 effective
\(k\)-点稳定子是恒等元，稳定子群概形仍有 infinitesimal directions；原
\(\operatorname{GL}_2\times\mathbb G_m\) 作用还保留 ineffective
\(\mathbb G_m\)-kernel。故“strict 分类完成”不等于“stack inertia 分类完成”。

## 7. 审计、转义事故与冻结纪律

本轮没有覆盖或生成式重写三个隔离包；只读读取最终 manifest、theorem 与
certificate，并以 check-only 方式重放验证。三个包均在集成前取得独立
P0--P3 绿灯。

集成主定理的第一次补丁在工具传递层吞掉了 inline TeX 的反斜杠。该中间态在
数据库冻结前由直接文件实读和 delimiter 扫描发现；随后使用 raw patch 整体
重写 Sections 27--30，并确认新增部分 inline delimiters 为 \(77/77\)、
display delimiters 为 \(10/10\)。因此损坏文本没有进入最终数据库快照。

## 8. 文献边界

本轮没有新增论文，也没有扩大任何“已读”声明。R040 复用了
CodexAIGC.binary_cubic_boundary 中已经下载、逐页定位且版本固定的
Delone--Faddeev/binary-cubic primary-source packet；R041/R042 的新结论由
隔离包内纸笔证明与可执行证书承担。中央 papers 表继续沿用既有
version-pinned catalogs，不新增 paper row。

## 9. 根仓库更新

根仓库新增 R040--R043、三个 experiment 记录与
SESSION-RESEARCH-006；Q002 显式更新为“一般仍开、但 R042 给出无限族”，
Q004 显式更新为“strict \(k\)-points 已解决、stack stabilizers 另题”。
README、主定理、result ledger、artifact map、replay 与 open queue 已同步。
