# Session 007：抽象 F2 Lean、加权 cancellation 前沿与 rank-zero inertia

## 1. 本轮集成结论

本轮把四项冻结成果纳入根研究项目：

1. R044：任意 letter type 上的 \(\mathbf F_2\) 自由词 derivation；
2. R045：generator-separated support 的 ambient Krull--Schmidt；
3. R046：完整三层 \(\{m,2m-1,2m\}\) 的严格不变量与 cancellation；
4. R047：小特征 rank-zero 的稳定子群概形与 stack inertia。

它们分别推进 Q003、Q002 与 Q004；同时新增 Q005，把已经完成的逐点
stabilizer 计算与仍开放的全局 quotient-stack/coarse-moduli 构造严格分开。

## 2. R044：任意字母的 F2 derivation 扩张

对任意类型 Letter 与任意有限稀疏 generator map

\[
\delta:\operatorname{Letter}\to\operatorname{Poly}(\operatorname{Letter}),
\]

Lean 文件 CodexAIGC.AbstractF2FreeDerivation.lean 构造了递归 word
derivation 及其 polynomial 线性扩张，并证明：

- word 层存在性、Leibniz 与唯一性；
- polynomial 层线性、系数意义 Leibniz 与唯一性；
- characteristic two 的 second-Leibniz 恒等式

  \[
  d^2(uv)=d^2(u)v+u\,d^2(v);
  \]

- generatorwise square-zero 推广到任意长度 word 与任意有限 sparse
  polynomial。

第二个文件给出与冻结三字母 Full53/GeneratorSquareZeroExtension 实现的
逐计算桥接。因此原来的 53-slot 假设是新抽象定理的字面特例。

边界没有扩大：这仍是 \(\mathbf F_2\) 的 Bool/XOR 模型，不是任意环上的
Koszul-sign theorem，也没有构造 quotient tensor algebra 的 universal
property、DG morphism category 或 80-orbit quotient。两个新文件在 Lean
4.31.0 下编译通过；独立审计确认没有 sorry、admit、自定义 axiom、unsafe
或 opaque。

## 3. R045/R046：更强的 weighted Krull--Schmidt 前沿

若有限正 support 满足

\[
S\cap\Sigma_{\ge2}(S)=\varnothing,
\]

则 generator maps 自动线性，但 differential 仍可含 nonlinear words。
对 differential 的全部 Taylor coordinates 作有限 dual，得到 colored
multioperator structure。把所有 partial operations 与 weight projections
生成的结合环记为 \(R\)，则 \(R\)-submodules 正好是 graded
multioperator ideals。不可分解 ideal 的 centroid 由 Fitting lemma 为
local；两套分解之间使用 canonical projection restrictions，而不是任意
module isomorphism，得到真正的 operation-isomorphism 配对。

于是每个 \(S\)-supported 对象即使允许在整个 weighted 范畴寻找因子，
其因子仍自动落回该 family，并具有 Krull--Schmidt 唯一性。cancellation
的精确量词是：\(A,B,C\) 均在同一 \(S\)-supported factor-closed
submonoid 中，且

\[
A*_kC\cong B*_kC\Longrightarrow A\cong B.
\]

它不声称可以消去任意 outside-support 公共因子。该定理覆盖完整区间
\([m,2m-1]\)，\(m\ge2\)，并包含不可线性化对象 \(dz=x^2\)。

对 \(m\ge3\) 的完整三层

\[
\{m,2m-1,2m\},
\]

写 \(X=V_m\)、\(Z=V_{2m-1}\)、\(Y=V_{2m}\)，则

\[
dX=dY=0,\qquad dZ=L+q,\qquad
L:Z\to Y,\quad q:Z\to X\otimes X.
\]

完整三角作用为

\[
L'=RLQ^{-1},\qquad
q'=(P\otimes P)qQ^{-1}+HLQ^{-1}.
\]

严格同构类由

\[
\bigl[(X,\ker L,q|_{\ker L})\bigr],\qquad
\operatorname{rank}L,\qquad
\dim\operatorname{coker}L
\]

完全决定。分裂 \(Z=\ker L\oplus U\)、\(Y=L(U)\oplus C\)，并取
\(H(Lu)=-q(u)\)，可消去 \(q|_U\)，规范地分出 reduced object、disk 与
top sphere。故该三层 family 也满足同样精确量词下的 ambient
Krull--Schmidt/cancellation。

有限 \(\mathbf F_2\) 压力窗只作回归：25 profiles、1,526 个
square-zero differentials、96 个 strict orbits、78 个 decomposable
orbits、241 个 stabilization maps、368 个 source evaluations，原子分解
歧义与 cancellation collision 均为零。一般定理不从这些有限数字推出。

## 4. R047：small-characteristic rank-zero inertia

对

\[
X=\Gamma^3(V),\qquad
G=GL(V)\times\mathbb G_m,\qquad H=GL(V),
\]

同态

\[
\Phi(g,s)=s\det(g)g
\]

给出分裂中心正合序列，kernel 为

\[
K=\{(rI_2,r^{-3})\}\simeq\mathbb G_m.
\]

因此

\[
\underline{\operatorname{Stab}}_G(T)
\simeq K\times\underline{\operatorname{Stab}}_H(T),
\qquad
[X/G]\simeq[X/H]\times BK.
\]

特征二的六类 cubic algebra 均得到完整 automorphism group scheme；
其中 \(k\times k[\epsilon]/(\epsilon^2)\) 对应
\(\mathcal D_2=\operatorname{Spec}k[r,s,s^{-1}]/(r^2)\)，Krull
dimension 为 1，reduced group 为 \(\mathbb G_m\)，但 Lie dimension
为 2，因此 non-smooth/nonreduced；
特征三每个 strict normal form 均得到闭稳定子方程、Lie algebra 与
geometric reduced part。对 square-class family，

\[
\mathcal O(\mathcal S_\kappa)
=k[x,x^{-1},z]/
\bigl(z^3,z^2-\kappa x^2(x^2-1)\bigr)
\]

是有限平坦 rank six、Lie dimension one、reduced part
\(\mu_2\) 的 non-smooth/nonreduced group scheme。非有理 characteristic
three 分支同样具有 rank six 与 Lie dimension one，即使 effective
\(k\)-point stabilizer 只有恒等元。

独立审计在特征二 separable quadratic 行发现了真实 P1：原稿把
\(\underline{\operatorname{Aut}}(k\times L)\) 错写成 constant \(C_2\)。
正确群概形是 rank-six finite-etale \(S_3\)-form；\(C_2\) 只是其
\(k\)-points。修复后，真实 \(\mathbf F_4\) 扩标回归看到稳定子点数由
2 变为 6。主、独立 verifier 与最终再审均通过。

## 5. 文献增量与严格边界

本轮新增并逐页读完 Drensky--Yu,
Cancellation conjecture for free associative algebras,
arXiv:math/0606517v1。其 Theorem 1.3 在任意域上证明

\[
R*_K K[z]\cong K\langle x,y\rangle
\Longrightarrow R\cong K[x],
\]

方法使用 Bergman centralizer theorem 与令 \(z=0\) 的 retract。它只处理
非 DG、rank-two free associative algebra 的相邻 cancellation 问题，
不是 R045/R046 的来源，也不能替代 weighted DG 证明。

四页逐页摘要为
CodexAIGC.literature_work/CodexAIGC.math.0606517v1.page_by_page.zh-CN.md。
主 literature catalog 现在有 16 条记录，其中 15 篇已读；Ginzburg 条目仍
明确标为 downloaded/metadata-verified，而不是 fully read。

## 6. 审计、转义与冻结纪律

本轮保留了四组有实质意义的修复记录。

1. smallchar 独立审计发现并修复上述 separable-quadratic group-scheme P1。
2. weighted theorem 的首次 Markdown 生成吞掉 TeX 反斜杠；在集成前整体
   重建。随后独立审计又要求明确 cancellation 的 \(A,B,C\) 量词，并缩小
   literal verifier 的 exact-profile metadata 声明；修复后重新重冻。
3. 根 theorem Sections 31--33 的第一次补丁也在工具传递层损坏 inline
   TeX。数据库重建前，从 Section 31 到 EOF 使用 raw here-string 生成
   unified diff，并由 apply_patch 整段重建；delimiter、裸命令、控制字符
   与人工实读检查全部通过。
4. 只读根集成终审发现 existing root DB 与 fresh init 只在
   R017.assumptions 上不收敛；init 增加 explicit refresh 后，五张表的
   全部非时间字段逐表完全一致。同组终审还把 characteristic-two
   dual-number inertia 精确改为 Krull dimension 1、reduced group
   \(\mathbb G_m\)、Lie dimension 2 的 non-smooth/nonreduced
   \(\mathcal D_2\)，把 Sections 11--12 同步到七个 Lean sources、R044、
   R047/Q005 的当前状态，并把 Section 0 的 \(\mathbb F_2\) baseline
   限定在 Sections 1--12；Sections 13--33 各自重设 base/profile 假设。
   同一终审还把 README 的 rank-zero completion 改为历史时态，并把
   Section 14 从最初的 targeted source verification 同步为随后已完成的
   arXiv:1711.01156v1 全文 20/20-page audit。

有限枚举、纸笔任意域证明、strict \(k\)-points 与 quotient-stack inertia
在所有根文档和数据库记录中继续分层，不互相替代。

## 7. 冻结哈希

- Lean manifest:
  \(01608237ea08c5cab8a362cf4c58d890ad16bb58f60994f4c14dbb800a5fee8d\)；
- weighted primary payload:
  \(656175b0c599650d752d165bef110218072fca118806765a891fb2ecbdb647e2\)；
- weighted literal payload:
  \(baeade54fa2b4ab13792aadc1f9ecaecd11d94e6cccc29f0df5ceb79d8a0c379\)；
- weighted manifest:
  \(c87548fad8193fd851dded5ad984a44305af04a3b65704bd7401e2c9677c3aca\)；
- smallchar manifest:
  \(144cb4da9239137d2616fdfaba703f318f7ee50e5f126269d53429f3a9b7ea04\)；
- Drensky--Yu PDF:
  \(46f264f446b7c0e7cd681ee446a15a198f7b9e504d12aa5b63f0fa6ff0113f98\)；
- Drensky--Yu page summary:
  \(eee47d798485507a54b4b13c41732da8ca2d5c5373f30956a86507b2a74c7646\)。

## 8. 根数据库冻结

CodexAIGC.init_database.py 连续执行两次后没有重复行，最终中央数据库为：

- results：52；
- experiments：40；
- papers：22；
- sessions：11；
- dependencies：105。

PRAGMA quick_check 返回 ok，foreign_key_check 返回空集。另以全新临时
数据库连续初始化两次，并对 results、papers、experiments、sessions、
dependencies 的全部非时间字段逐表比较，均与根数据库完全相同。最终
CodexAIGC.research.sqlite3 大小为 208,896 bytes，SHA-256 为

`7c45ff4d4ea6003755acd11c860ad9d5f259d7b0ab2e117d29affbd67210c758`。

## 9. 后续开放问题

1. Q005：构造全 rank-zero quotient stack 的 coarse/good moduli，并分类
   nonrational characteristic-three rank-six stabilizer 的 descent forms；
2. Q002：越过 generator-separated 与完整三层 family，继续寻找一般
   weighted cancellation theorem 或反例；
3. Q003：把 F2 arbitrary-letter Lean theorem 推到任意 base ring、Koszul
   signs、quotient tensor universal property 与 80-orbit certificate；
4. 继续 \((1,1,r)\) 与更一般 weighted higher-operation normal forms；
5. 继续 target paper 与相关 cancellation 文献的逐页/session 数据库。
