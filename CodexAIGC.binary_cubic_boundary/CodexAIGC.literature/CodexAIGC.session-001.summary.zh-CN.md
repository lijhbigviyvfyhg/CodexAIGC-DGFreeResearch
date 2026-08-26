# Session 001：`rank(W)=0` binary-cubic 边界文献凝练

日期：2026-08-26。阅读方式：每篇先做全文 layout 文本索引，再逐段核读
与本问题直接相关的页；公式密集页另渲染为 PNG 目视核对。以下每篇一段，
页码均指本地归档版本。

**Cremona, arXiv:2212.02120v4（14 页；另核 v1，13 页）。** v4 第 2 页
把问题限定在 `char(K) != 2,3` 并陈述 Cardano invariant 的等价判据；
第 4 页定义 twisted `GL_2` 作用，给出 discriminant、Hessian、cubic
covariant 的变换律与 syzygy，并把 resultant 明定为 `8 Delta^3`；第
11--12 页把 squarefree cubic 的自同构群认作 Galois 根作用在 `S_3`
中的 centralizer。v1/v4 源码和第 4 页对照发现：v1 的 Hessian 变换律
多写一个 `det(M)`，v4 已删去；定理编号也由分节编号改为连续编号。故本
项目固定引用 v4，并把 Cremona 的范围严格限制在 `char != 2,3`。

**Bhargava--Shankar--Tsimerman, arXiv:1005.0672v3（38 页）。** 第 4--6
页是本任务的核心：Theorem 9 在 twisted action
`det(gamma)^(-1) f((x,y)gamma)` 下给出 binary cubic 与 cubic ring 的
Delone--Faddeev 双射；公式 (10)--(11) 明写乘法表；Proposition 10 证明
form 与 algebra 判别式相等；Proposition 12 识别 stabilizer 与 algebra
automorphism。第 6 页随后明确说同样证明适用于 `C,R,Q,Q_p,Z_p,F_p`
等基环。因此域上三维交换含幺代数是完整轨道不变量，而不是只在整数格点
成立的类比。

**Lőrincz--Raicu--Weyman, arXiv:1712.09932v1（30 页）。** 第 1 页在
`Sym^3(C^2)` 的 natural `GL_2` 作用下列出四轨道：零、线性式立方、
二重根加单根、三个不同根，并指出立方轨道闭包是 twisted cubic 的仿射
锥、二重根层闭包是 discriminant hypersurface、squarefree 层稠密；
第 14 页表列代表和 natural-action stabilizer。其几何轨道与本问题相同，
但 stabilizer 不能照抄：本项目作用经 `Phi(g,s)=s det(g)g` 拉回 twisted
作用，每个 stabilizer 都多一个中心 `G_m` 核。

**Bhargava--Elkies--Shnidman, arXiv:1610.05759v1（25 页）。** 第 7 页
开始在固定 discriminant 的 `SL_2` 轨道中使用 binary cubics；第 10--11
页明写 scaled cubic 的 Hessian、Jacobian derivative 和 syzygy。第 11
页说明这些恒等式至少可追溯到 Hilbert，并指向 Schur 的处理，同时给出
可直接展开复算的现代公式。本任务只借此核对经典不变量的规范化，不把
fixed-discriminant `SL_2` 轨道误当成全空间的 diagonal `GL_2 x G_m`
轨道。

**Xiao, arXiv:1610.09208v2（14 页）。** 第 3 页回顾三个不同几何根的
projective stabilizer 为 `S_3`；第 6--7 页 Theorem 3.1 按因式分解和
判别式给 rational automorphism group。它与 Cremona v4 Theorem 18 的
centralizer 描述相符，可作独立一手交叉检查；但它研究 nonzero
discriminant 的 projective/rational automorphisms，不覆盖零、三重根和
二重根的 affine closure 分层。

**Kulkarni--Ure, arXiv:2103.16691v1（25 页）。** 第 1 页明确研究的是
nondegenerate cubics 对变量的 natural untwisted `GL_2` quotient；第
15--16 页附近把它解释成 `j=0` elliptic curve 加 CM-invariant
3-torsion Brauer class 的模问题。这说明没有外部总体标量的 untwisted
问题确实保留更多模参数。对当前任务它主要是一条否定性边界：不得混用其
模空间、Cremona 的 twisted action、或三个 tensor slots 独立换基的
`GL_2^3`。

**本 session 的数学凝练。** 在 `char != 3` 时，rank-zero tensor 空间
`Gamma^3(V)` 与 ordinary binary cubics 等变同构；当前
`GL_2 x G_m` 作用的轨道经分裂满射 `Phi` 等同 twisted `GL_2` 轨道，
故完整分类是三维交换含幺代数同构类，stabilizer 为中心 `G_m` 乘代数
自同构群。代数闭且 `char != 2,3` 时得到四轨道和一条严格闭包链；任意
非闭域的 squarefree 层精确由 étale cubic algebra 分类。特征 2 仍可用
同一 cubic-algebra 对应；特征 3 必须保留 mixed divided-power 坐标，
其 perfect-field 正规形由本项目直接证明并以 `F_3/F_9` 穷举验证，
imperfect-field 的统一显式参数表仍标为 OPEN。
