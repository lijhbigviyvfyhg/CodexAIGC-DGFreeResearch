# Q005 文献核验：rigidified 商、full DG 商与有限 stabilizer

## 1. 检索范围、版本与保存策略

检索日期：2026-08-26。检索问题是：

1. 仿射 quotient stack 何时具有 good 或 adequate moduli space；
2. 几何约化性在任意特征下的精确群概形假设；
3. finite flat stabilizer 的 linearly reductive 判据；
4. 上述结论能否用于含二次平移群 \(W\simeq\mathbb G_a^4\) 的 full DG
   自同构群。

纳入标准是能够直接核验定义、商定理、universality、几何约化性或有限群
概形判据的原始论文。最终纳入 Alper 的两篇原始论文、AOV 原论文及其
corrigendum。PDF、原始 pdftotext 文本和去除异常 C0 字符的 clean
搜索副本均保存在 CodexAIGC.literature/。原始抽取文本未改写；clean
副本仅服务全文检索。研究数据库是根数据库的隔离 snapshot，本包不修改
根数据库。

## 2. 三种群作用必须分开

本包涉及三个不同的 quotient stack。

- \(H=\operatorname{GL}_2\) 以
  \(h\star T=\det(h)^{-1}h^{\otimes3}T\) 作用在
  \(X=\Gamma^3(k^2)\) 上。这是有效的四维表示。
- \(G_0=\operatorname{GL}_2\times\mathbb G_m\) 是把
  \(z\mapsto\gamma z\) 保留、把二次平移 rigidify 掉后的线性群。
  它通过 \(\Phi(P,s)=s\det(P)P\) 作用，核
  \(K=\{(tI,t^{-3})\}\simeq\mathbb G_m\)。
- full DG 自同构群是
  \(\widetilde G=W\rtimes G_0\)，其中
  \(W=V^{\otimes2},+\simeq\mathbb G_a^4\) 对应
  \(z\mapsto\gamma z+h\)。作用为
  \((P,s)\cdot h=sP^{\otimes2}h\)。令
  \(N=W\rtimes K\)，则
  \(1\to N\to\widetilde G\to H\to1\) 分裂，且 \(N\) 在 \(X\)
  上平凡。因此 full DG 商是 \([X/H]\) 上的相对 \(BN\)-gerbe，
  不是 \([X/H]\times B\mathbb G_m\times B\mathbb G_a^4\)。

文献结论给出：\([X/H]\) 在特征零有 good moduli，在任意特征有
adequate moduli；\([X/G_0]\) 亦然。但含 \(\mathbb G_a^4\) 的
\([X/\widetilde G]\) 在任意特征都既不 good 也不 adequate。三个商的
严格轨道、仿射不变量环和点值 categorical quotient 仍相同。

## 3. Jarod Alper, *Good moduli spaces for Artin stacks*

- arXiv:0804.2242v3，2009-10-19。
- 期刊版：*Annales de l'Institut Fourier* 63 (2013)，
  DOI 10.5802/aif.2833。
- 本地 PDF：CodexAIGC.Alper_good_moduli_0804.2242v3.pdf。

### 逐 section 凝练

- Definition 4.1：good moduli morphism 的两条件是
  cohomologically affine 与
  \(\mathcal O_Y\xrightarrow{\sim}\phi_*\mathcal O_{\mathcal X}\)。
- Theorem 4.16：good moduli 具有闭像、闭包相交点被识别等几何性质，
  并给出到 scheme 的 universality；Theorem 6.6 把 universality 提升到
  algebraic-space 目标。它们不把 quotient 的几何点误认成 strict
  \(k\)-orbit。
- Definition 12.1：群概形 \(G\to S\) linearly reductive 的定义是
  \(BG\to S\) cohomologically affine。
- Theorem 12.15：good/cohomologically affine quotient 的闭
  stabilizer 必须 linearly reductive。因而非 linearly reductive
  stabilizer 可以排除 good moduli。
- Theorem 13.2：linearly reductive 群作用于 affine scheme 时，
  \([\operatorname{Spec}A/G]\to\operatorname{Spec}(A^G)\) 是 good
  moduli morphism。

Example 12.4 讨论的是相应整数基底例子；它本身不足以证明“每个正特征域上
\(\operatorname{GL}_2\) 都不 linearly reductive”。本包对此不用该例子
作全称引用，而使用 Nagata 分类在 Alper adequate 论文 §9.1 中的精确
陈述。

## 4. Jarod Alper, *Adequate moduli spaces and geometrically reductive group schemes*

- arXiv:1005.2398v3，2026-03-22 修订版。
- 期刊版：*Algebraic Geometry* 1 (2014)，
  DOI 10.14231/AG-2014-022。
- 本地 PDF：CodexAIGC.Alper_adequate_moduli_1005.2398v3.pdf。
- 本包固定 v3 的编号，不沿用旧版 theorem numbering。

### 逐 section 凝练

- Definition 5.1.1：adequate moduli 以幂提升条件取代 good moduli
  所需的 exactness，同时要求结构层同构。
- Theorem 5.3.1：adequate moduli morphism universally closed 且
  universally submersive；几何点被识别当且仅当闭包相交；每个 fiber
  有唯一闭点。
- Theorem 7.2.1：对 locally separated 或 Zariski-locally
  affine-diagonal 的代数空间目标有 universality。故本包的 coarse
  nonexistence 结论严格限定为 locally separated coarse space。
- §9.1 在代数闭特征 \(p\) 域上引用 Nagata 的精确 linear-reductivity
  分类：\(G\) linearly reductive 当且仅当 \(G^0\) 是 torus 且
  \(G/G^0\) 的阶与 \(p\) 互素。原始引用为
  Masayoshi Nagata, “Complete reducibility of rational
  representations of a matric group,” *J. Math. Kyoto Univ.* 1
  (1961/1962), 87–99。
- Theorem 9.1.4：geometrically reductive 群概形作用于 affine
  scheme 时，不变量给出 adequate moduli morphism。
- Theorem 9.4.1（Matsushima 型判据）：若 \(G\) geometrically
  reductive、\(H\subseteq G\) flat、有限呈且分离，并且 \(G/H\) affine，
  则 \(H\) geometrically reductive；当 \(G\) affine 时逆命题也成立。
  本包在特征三对完整 stabilizer 的 geometric reduced subgroup 使用它。
- Theorem 9.7.6：在有限呈、平坦、分离等正文假设下，几何约化等价于
  geometric fibers 的 reductivity。特别地，reductive group scheme
  给出任意特征的 adequate 仿射商。

对本包：

- \(H\simeq\operatorname{GL}_2\) 与 \(G_0\) 的约化部分满足上述有限呈、
  平坦、分离假设，所以任意特征 geometrically reductive；
- 特征零时 reductive 群 linearly reductive，得到 good 商；
- 正特征时 Nagata 判据排除 \(\operatorname{GL}_2\) 的 linear
  reductivity；
- \(\widetilde G\) 是 smooth connected，且含非平凡 unipotent 正规子群
  \(W\simeq\mathbb G_a^4\)，故既非 reductive，也非 geometrically
  reductive；因此 full DG affine quotient 不是 adequate，更不是 good。

## 5. Abramovich–Olsson–Vistoli, *Tame stacks in positive characteristic*

- arXiv:math/0703310v1，2007-03-11。
- 期刊版：*Annales de l'Institut Fourier* 58 (2008)，
  DOI 10.5802/aif.2378。
- 本地 PDF：CodexAIGC.AOV_tame_stacks_math.0703310v1.pdf。

### 逐 section 凝练

- Definition 2.9：well-split finite group scheme 是 tame constant
  group 与 diagonalizable group 的半直积。
- Proposition 2.10：locally well-split finite group scheme
  linearly reductive。
- Theorem 2.19：finite flat finitely presented 群概形的 linear
  reductivity、locally well-split 及 geometric fibers well-split
  等条件等价。

这些结果适用于特征三 semistable stabilizer
\(\mathcal S_1\simeq\mu_3\rtimes\mu_2\)：\(\mu_3\) 是
diagonalizable，\(\mu_2\) 是 tame constant，故
\(\mathcal S_1\) linearly reductive。注意这里 \(\mu_3\) 非约化但
仍 linearly reductive；不能用“群概形非约化”否定 good quotient。

## 6. AOV corrigendum

- Dan Abramovich, Martin Olsson, Angelo Vistoli,
  *Corrigendum to “Tame stacks in positive characteristic”*，
  *Annales de l'Institut Fourier* 64 (2014), 945–946，
  DOI 10.5802/aif.2869。
- 本地 PDF：
  CodexAIGC.AOV_corrigendum_10.5802_aif.2869.pdf。

Corrigendum 指出原文 Lemma 2.14 与 Proposition 3.6 中使用 Lie algebra
的论证对 local group schemes 不成立。它要求删去 Lemma 2.14 的第二个
证明；原文基于 cotangent complex 的另一个证明仍成立，但 deformation
计算多出一项。Corrigendum 同时替换 Proposition 3.6 证明中的一个段落。
它没有撤回或更改本包实际使用的 Definition 2.9、Proposition 2.10 与
Theorem 2.19。因而 stabilizer 判据的引用仍有效，但文献记录必须同时保留
corrigendum，不能把原论文当成未经修订的孤立来源。

## 7. 证据边界

- 文献支持 good/adequate 定义、affine quotient 定理、orbit-closure
  识别和限定目标类别的 universality；它们不把 \(\operatorname{Proj}\)
  的一个点解释成 quotient stack 没有 inertia。
- AOV 支持 finite stabilizer 的 linearly reductive 判据；
  \(\mathcal S_1\) 的具体方程、fppf 齐性空间证明及
  \(\mu_3\rtimes\mu_2\) 分解由本包证明。
- 特征二、三的全次数不变量环由开轨道、generic fiber 与 faithfully
  flat descent 证明；脚本中的有限次数线性代数只作回归，不冒充证明。
- full DG 商含 \(W\simeq\mathbb G_a^4\)，因此 rigidified 商的
  good/adequate 结论不得直接转移到 full stack。

## 8. AI 使用声明

本报告由 AI 辅助检索、下载、公式核验与逐节凝练。定理编号、适用假设和
corrigendum 边界均对本地原始 PDF 或期刊官方页面重新核验；搜索摘要未被
当作最终证据。
