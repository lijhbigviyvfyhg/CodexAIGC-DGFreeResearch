# Session 001 综合研究摘要

日期：2026-08-25 至 2026-08-26  
状态：阶段性成果已冻结；长程任务继续开放。

## 一、最重要的结论修正

标准全一次生成元情形并不对应“有限维交换代数”，而是对应有限维
**结合、通常非交换、可无幺**代数。设 `A=T(V)` 且 `d(V)` 包含于
`V tensor V`，则 `d^2=0` 等价于 `Delta=d|V` 共结合；有限维对偶把
`Delta` 变成结合乘法。只有额外要求 `Delta` 余交换时，对偶乘法才交换。

反例在任意域成立：

\[
d(x)=x^2,\qquad d(y)=xy.
\]

其对偶满足 `X^2=X, XY=Y, YX=Y^2=0`，因此非交换。这个反例的
`F_2` 系数版本已经由 Lean 4.31 验证。

这一区分改变了后续分类的目标范畴，也解释了目标论文第四节列表为何与
二维结合代数的已知分类发生严重冗余。

## 二、`F_2` 的 `(1,1,2)` 完全穷举

令

\[
A=\mathbf F_2\langle x,y,z\rangle,
\qquad |x|=|y|=1,\quad |z|=2.
\]

一般次数 `+1` 微分共有 22 个二元系数。完整计算结果为：

- 候选参数：`2^22=4,194,304`；
- `d^2=0` 的微分：1,096 个；
- 完整分次自同构群阶：96；
- DG 同构类：80 个；
- minimal：1,000 个参数点、78 类；
- nonminimal：96 个参数点、2 类；
- Burnside 固定点总和：7,680。

轨道大小分布为

\[
1^2,\ 2^1,\ 3^{14},\ 6^{35},\ 12^8,\ 24^9,\ 48^{11}.
\]

这里的自同构不只是 `GL_2(F_2)`：还必须允许
`z -> z+h(x,y)` 的任意二次平移。遗漏这 16 个平移会系统性过计数。

nonminimal 两类的正规形为

\[
(dv,dw,dz)=(z,0,0),\qquad (z,w^2,0).
\]

它们各有 48 个参数点、稳定子阶 2，并可由 `H^1` 区分。两套独立
枚举器、逐自由词 `d^2` 检查、群闭包与结合律、orbit--stabilizer、
Burnside 以及 Rethlas 生成的第三审计程序全部一致。

## 三、minimal 层的概念分类

令 `U=kx+ky`。一般域上采用带符号的统一写法

\[
d(u)=q(u),\qquad
d(z)=\tau+\chi_Lz-z\chi_R.
\]

则：

1. `q^*` 给 `B=U^*` 一个二维结合、可无幺乘法；
2. `chi_L,chi_R:B->k` 是有序的乘法 characters，零 character 允许；
3. `tau` 是一维双模 `_{chi_L}k_{chi_R}` 上的三次 cocycle；
4. `z -> gamma z+h` 把 `tau` 改成标度后的同调类，并加入
   Hochschild coboundary。

实际出现的复形明确为

\[
C^n_{\rm nu}(B,M)=\operatorname{Hom}_k(B^{\otimes n},M).
\]

它逐链等同于外部幺化 `B^+=k+B` 的 normalized Hochschild 复形，故

\[
HH^n_{\rm nu}(B,M)
\cong HH^n(B^+,M)
\cong \operatorname{Ext}^n_{(B^+)^e}(B^+,M).
\]

这不是一个未定义约定下的 `Ext_{B^e}`。换基方向也必须按对偶的逆变性
书写。`F_2` 中共有 28 个 based 共结合 `q`，在 `GL_2` 下形成 8 个
二维结合代数块，其 minimal DG 类贡献为

\[
52,5,2,4,4,5,1,5,
\]

总计 78。理论 quotient 与独立枚举冻结的 78 个完整 DG 轨道逐个相等。

## 四、三维代数与受限 `A_infinity` 变体

characters 给出一个三维带标记的 split square-zero extension

\[
E=B\oplus ke,\qquad
be=\chi_L(b)e,\quad eb=\chi_R(b)e,\quad e^2=0.
\]

普通代数 `E` 本身不能恢复 DG 类，因为它忘记 `[tau]`。例如二维零代数
配零 characters 时，`tau=0` 与 `tau=x tensor x tensor x` 给出同一个
`E`，却是不同 DG 类。

准确的增强对象是两项分次空间 `B[0]+ke[-1]` 上的受限 minimal
`A_infinity` 结构：`m_2` 来自 `E`，`m_3:B^tensor3->ke` 表示 cubic 类，
其余高乘法为零；只考虑与 DG 二次平移相符的 triangular 同构。这里没有
声称分类任意三维 `A_infinity` 代数。

## 五、一般域与 `F_3`

一般域完整分次自同构为

\[
u\mapsto Pu,\qquad z\mapsto\gamma z+h,
\]

其中 `P in GL_2(k)`, `gamma in k^times`, `h in U^tensor2`。一个在整数
系数上展开的验证器核对了全部 53 个自由词槽、右 character 的负号、
Hochschild `delta` 与 characteristic 2 specialization。

nonminimal 层在每个域仍恰有上述两类。minimal 层在一般域还要除以
`k^times` 的标度作用。

作为首个非二元精确表，`F_3` 的结果为：

- 121 个 based 结合乘法，8 个代数块；
- minimal 合法参数点 17,865，DG 类 188；
- nonminimal 参数点 1,944，DG 类 2；
- 总参数点 19,809，总 DG 类 190；
- minimal 块贡献 `162,5,2,4,4,5,5,1`；
- 完整群阶 7,776。

Hochschild 分阶段 quotient 与直接作用在全部 17,865 点上的轨道分解
一致，且所有自由词 `d^2`、生成元 intertwining、稳定子和 Burnside
证书均通过。

## 六、coproduct

在 connected unital associative DG 范畴中，

\[
T(V) *_k T(W)=T(V\oplus W),
\]

微分为 block sum，profile 相加。因此固定 `(1,1,2)` 并不对 coproduct
封闭。标准全一次层在有限对偶后变成有限维代数直积；结合有限维代数的
indecomposable ideal 唯一分解，得到自由交换 isoclass monoid、
Krull--Schmidt 与 cancellation。

在当前 `F_2` 有限 profile 窗口内，80 个 `(1,1,2)` 类中：

- 18 个可分解；
- 62 个不可分解；
- 有 22 个 block-sum witnesses；
- 未出现递归原子因子多重集歧义。

这只是有限窗口证据；一般 weighted cancellation 仍开放。

随后又完成了下一 mixed profile `(1,2,2)` 的双实现审计：

- 13 个二元参数、8,192 个候选；
- 128 个平方零微分；
- 完整 24 阶分次自同构群下 18 个 DG 类；
- 7 个可分解、11 个不可分解；
- 27 个互异的非零自由词系数方程；
- Burnside 固定点总和 `432=24*18`；
- 在总 profile 固定为 `(1,2,2)` 的穷尽范围内，cancellation 反例为 0。

最后一项是严格限定范围的有限计算结论，不能外推成一般 cancellation
定理。

## 七、目标论文审计与相关文献

已逐页审计 arXiv:1805.02001v1 的 29/29 页，并建立包含目标论文在内的
13 篇本地文献库。每篇均保存 PDF 与阅读状态，目标论文另有逐页中文
凝练；相关论文有 session 级摘要。

论文第四节的二维代数列表在代数闭、特征零假设下可显式归约：

- `B3 ~= B7 ~= B10`；
- `B4 ~= B9 ~= B11`；
- `B5 ~= B8`；
- 两参数族按 `st=1` 与 `delta=s(t-1)^2+4` 实际只有四个同构值。

这些归约由显式换基和符号程序核对，而非仅凭表格名称匹配。

## 八、形式化与独立验证

两项 Lean 4.31 结果均无 Mathlib、`sorry`、`admit` 或额外 `axiom`：

- 标准层非交换对偶反例，重要性 5/5、相关性 5/5；
- rank-one 正规化之后的 12 个 `d^2(w)` 系数与两种闭向量空间，
  重要性 5/5、相关性 5/5。

第一轮完整 Rethlas generation--verification--repair 已结束：初始 verifier
发现一个 crisscross 指标转录错误和一个 lemma 证明范围过宽；修复后的
blueprint 获得 `correct`，零错误、零 gap。第二轮针对 minimal Hochschild
分类的独立 Rethlas 审计重算了 28/8/1000/78 与 Burnside 7,488。首次
发布稿因 JavaScript 字符串转义把 LaTeX `backslash-v/backslash-b/backslash-t`
变成控制字符；该稿已保留为负证据。审计器从原始 rollout 确定性恢复
零控制字符文本，再单独提交 clean verifier。新 run
`20260825T162539Z_903cce37a123` 返回 `correct`，零错误、零 gap；只有
clean SHA256 `d4a485...9504` 的版本被重新发布。

## 九、数据库与证据等级

`CodexAIGC.research.sqlite3` 由单一初始化脚本生成，记录：

- 带重要性/相关性评分的结果和问题；
- 实验、约定、实现路径、验证方式与 artifact hash；
- 本地论文及阅读状态；
- 结果依赖关系；
- session 摘要与尚未解决事项。

主 ledger 与数据库区分四种证据：定义推导、证明、形式化证明、有限穷举。
有限计数不会被表述为纯理论推论；一般域定理也不会冒充逐域显式轨道表。

## 十、下一阶段

优先级最高的开放方向是：

1. 计算 `F_5` minimal 表，观察 188 类到更大有限域时的增长机制；
2. 从已经完成的 `(1,2,2)` 继续扩大 mixed profile 的 coproduct 搜索，
   寻找 weighted cancellation 的最小反例或可证明的充分条件；
3. 在 Lean 中补上 rank-one normalization，再扩展到完整 53 槽；
4. 继续增加相关论文和逐 session 阅读摘要，并单独审计目标论文的
   Proposition 6.2 在小 `n` 情形的边界。
