## Material Passport

- **Artifact ID**：Q002-F2-GENERAL-CANCELLATION-WINDOW-01
- **类型**：确定性有限分类与反例搜索报告
- **状态**：VERIFIED（主实现与不导入主实现的 literal-word 实现已核对完整
  comparison payload、全部 orbit records、分解 witnesses 与 stabilization map rows）
- **域**：\(\mathbf F_2\)
- **对象**：有限正权生成空间上的 connected unital associative tensor DG algebra
- **同构**：保持单位、权重和微分的严格 DG 代数同构
- **coproduct**：在 \(\mathbf F_2\) 上 amalgamated free product
- **比较 payload SHA-256**：`c32312dcb732fb1525ceb3ddc51d8f8165a506926781aae34f110f3539528f14`
- **主数学 payload SHA-256**：`812ff968789944c15621d43f5bfa33a4ac028300bde95ad0fcf5ced69add62ec`

# 一般 weighted tensor DG algebra 的首个 cancellation 反例搜索窗口

## 1. 结论先行

在下面精确冻结的 \(\mathbf F_2\) 窗口内，**没有**找到 strict coproduct
cancellation 反例，也没有找到原子分解多重集不唯一的对象：

1. **窗口 A**：总生成元数不超过 4，全部生成元权重属于
   \(\{2,3,4,5\}\)，微分参数位数不超过 16；
2. **窗口 B**：恰有一个 degree-one generator，总生成元数不超过 3，其余
   权重属于 \(\{2,3,4,5\}\)，微分参数位数不超过 20。

两个窗口的并对 proper generator subprofiles 封闭。窗口 A 的盒子里只有

\[
(2,2,2,5)
\]

超过 cutoff：它有 27 个微分参数，即 \(2^{27}=134,217,728\) 个原始微分，
本包没有对它作抽样，也不对它作结论。窗口 B 没有 cutoff 排除项。

> **有限窗口定理。** 对本包纳入的每个 target profile \(P\)，以及每个有序
> profile 分割 \(P=Q\sqcup R\)，固定任意 \(R\)-profile 对象 \(C\) 后，映射
> \[
> [A]\longmapsto[A*_{\mathbf F_2}C]
> \]
> 在所有 \(Q\)-profile 严格同构类上是单射。并且，每个 \(P\)-profile 对象
> 的非平凡 coproduct 原子因子同构类多重集唯一。

这是一条由完全穷举证明的有限窗口定理，不外推为一般 weighted 范畴的
cancellation 定理。

### 评级

| 结果 | 重要性 | 相关性 | 状态 |
|---|---:|---:|---|
| 首批既有 support 定理外 profiles 的完整三角群分类 | 5/5 | 5/5 | VERIFIED |
| 83 个非空 profiles 的原子多重集唯一 | 5/5 | 5/5 | VERIFIED，仅限冻结窗口 |
| 910 个稳定化映射全部单射 | 5/5 | 5/5 | VERIFIED，仅限冻结窗口 |
| 一般 weighted cancellation | 5/5 | 5/5 | OPEN |

## 2. 精确总数

| 项目 | 数值 |
|---|---:|
| 非空 profiles | 83 |
| 原始 degree-one derivations | 1,233,732 |
| 满足 \(d^2=0\) 的微分 | 87,647 |
| 完整分次三角自同构群轨道 | 7,181 |
| coproduct-不可分解轨道 | 6,687 |
| 可分解轨道 | 494 |
| 原子多重集有歧义的轨道 | 0 |
| 固定公共因子的稳定化映射 | 910 |
| source-class evaluations | 1,458 |
| cancellation collisions | 0 |

完整逐 profile、逐轨道、稳定子、分解 witness 与全部稳定化映射保存在
`CodexAIGC.general_cancellation_certificate.json`；因此表中的零不是由摘要数据
或随机抽样得到的。

## 3. 为什么枚举确实使用了完整三角群

设 profile 中 weight \(w\) 的 generator 数为 \(m_w\)，自由词空间
\(T(V)_w\) 的维数为 \(a_w\)。任一保持权重的自由代数自同构在 weight \(w\)
生成元上的限制必为

\[
V_w\longrightarrow V_w\oplus T^{\ge2}(V)_w,
\]

其中 \(V_w\to V_w\) 的线性部分可逆。反之，由正权三角性，每个这样的选择都
给出自同构。因此完整群阶为

\[
\boxed{
\prod_w |GL_{m_w}(\mathbf F_2)|\,
2^{m_w(a_w-m_w)}.
}
\]

主实现用同权 elementary transvections 和每个 elementary shift

\[
v\longmapsto v+u,
\qquad u\in T^{\ge2}(V)_w
\]

生成群，并对每个 profile 验证所得闭包阶数等于上式。独立实现反过来直接枚举
所有可逆 block matrices 与所有 decomposable shifts，再计算共轭作用

\[
d\longmapsto g d g^{-1}.
\]

所以这里没有把完整严格同构问题误缩成 \(\prod_wGL(V_w)\) 的线性作用。

## 4. \(d^2=0\) 与 coproduct 搜索的完备性

profile \((w_1,\ldots,w_r)\) 的微分参数空间维数是

\[
D=\sum_i\dim_{\mathbf F_2}T(V)_{w_i+1}.
\]

程序穷尽全部 \(2^D\) 个取值，并在每个自由生成元上 literal 地计算
\(d(dv)\)。在特征二，Koszul 符号仍按分次导子规则实现，只是
\(-1=1\)；平方中的交叉项成对消去。因此生成元上的 \(d^2=0\) 等价于整个
tensor algebra 上的 \(d^2=0\)。

若 \(A\cong B*C\)，则 indecomposable quotient 满足

\[
Q(A)\cong Q(B)\oplus Q(C)
\]

作为分次向量空间。因此因子的 profiles 必是 target profile 的 proper
subprofiles。对每个 profile 分割，程序把两个已分类代表嵌入到坐标 blocks，
再取 target 的完整三角群轨道。任意实际因子分解的分次子空间分解可由同权
\(GL\) 部分移到这种坐标分解，所以这个 block test 不遗漏非坐标分解。

程序按生成元总数递增递归记录所有原子多重集。由于窗口对 proper profiles
封闭，这完整覆盖了每个已纳入 target 的全部非平凡 coproduct 分解。随后对每个
固定公共因子轨道逐一检查稳定化映射的 fibers；fiber 中出现两个不同 source
轨道才会构成 \(A*C\cong B*C\) 而 \(A\not\cong B\) 的证书。

## 5. 首批既有 support 定理之外的 profiles

在 weight \(2,\ldots,5\) 的部分，真正越出此前 generator-separated 与固定
三层 support 定理的最小 supports 是

\[
\{2,3,5\},\qquad \{2,4,5\},\qquad \{2,3,4,5\}.
\]

本窗口覆盖这些 supports 上总生成元不超过 4 的全部 9 个 profiles：

| profile | 参数位 | \(d^2=0\) | 群阶 | 轨道 | 可分解 | 原子 | 歧义 |
|---|---:|---:|---:|---:|---:|---:|---:|
| (2,3,5) | 4 | 8 | 4 | 6 | 5 | 1 | 0 |
| (2,2,3,5) | 15 | 4,364 | 96 | 166 | 62 | 104 | 0 |
| (2,3,3,5) | 9 | 92 | 96 | 16 | 12 | 4 | 0 |
| (2,3,5,5) | 6 | 24 | 96 | 7 | 7 | 0 | 0 |
| (2,4,5) | 4 | 9 | 2 | 7 | 3 | 4 | 0 |
| (2,2,4,5) | 13 | 4,097 | 96 | 109 | 57 | 52 | 0 |
| (2,4,4,5) | 7 | 35 | 24 | 8 | 7 | 1 | 0 |
| (2,4,5,5) | 8 | 70 | 12 | 13 | 8 | 5 | 0 |
| (2,3,4,5) | 10 | 72 | 8 | 36 | 19 | 17 | 0 |

仅针对这 9 个 target profiles，另有 290 个稳定化映射、512 个 source-class
evaluations，仍为 0 collisions。

### 5.1 两个最小显式边界

对 profile \((2,3,5)\)，写生成元为

\[
|a|=2,\quad |b|=3,\quad |c|=5.
\]

其唯一 coproduct-不可分解严格轨道可取

\[
da=db=0,\qquad dc=a^3+b^2.
\]

该 profile 共 6 个轨道，其余 5 个均可分解。

对 profile \((2,4,5)\)，写

\[
|a|=2,\quad |b|=4,\quad |c|=5.
\]

四个原子代表可取

\[
dc=ab,\qquad dc=ba,\qquad dc=ab+ba,
\qquad dc=a^3+ab+ba,
\]

其余 generator differential 为零。这里完整群包含真正的 nonlinear 换元

\[
b\longmapsto b+a^2.
\]

例如它把 \(dc=ab\) 与 \(dc=ab+a^3\) 放进同一个严格轨道。若只使用线性群，
轨道计数与上述分类都会错误。

## 6. degree-one 相邻窗口

本包也完整纳入恰有一个 degree-one generator、总生成元数不超过 3 的全部
profiles。几个新的高成本边界如下：

| profile | 参数位 | \(d^2=0\) | 群阶 | 轨道 | 可分解 | 原子 | 歧义 |
|---|---:|---:|---:|---:|---:|---:|---:|
| (1,4) | 4 | 8 | 2 | 6 | 2 | 4 | 0 |
| (1,5) | 4 | 8 | 2 | 6 | 2 | 4 | 0 |
| (1,2,4) | 15 | 532 | 64 | 157 | 11 | 146 | 0 |
| (1,2,5) | 20 | 9,408 | 512 | 4,183 | 13 | 4,170 | 0 |
| (1,3,4) | 11 | 128 | 16 | 34 | 12 | 22 | 0 |
| (1,3,5) | 12 | 220 | 32 | 66 | 12 | 54 | 0 |
| (1,4,5) | 11 | 128 | 16 | 34 | 12 | 22 | 0 |

特别地，\((1,2,5)\) 的 20 位原始空间已完整遍历，并非抽样。

## 7. 双实现与重现

主实现使用 bit-packed noncommutative polynomials、elementary group closure
与 orbit BFS。独立实现不 import 主实现，使用 `frozenset` literal words，
直接枚举完整 triangular group 后取轨道。两者逐 profile 比较：

- 全部 square-zero state-list SHA-256；
- 完整群阶与 elementary generator 数；
- 轨道数与 orbit-size histogram；
- 可分解/原子/歧义计数；
- 全部 7,181 条非空 orbit records，包括代表、像坐标、微分文本、轨道与稳定子
  大小、原子 signatures；
- 全部 739 条 decomposition witness rows；
- 全部 910 条 stabilization map rows、source evaluations 与 collision 数。

共同 comparison hash 为

`c32312dcb732fb1525ceb3ddc51d8f8165a506926781aae34f110f3539528f14`。

所有 payload hash 都先作一次 JSON write/read normalization，再对排序键、无空白的
UTF-8 JSON 取 SHA-256；因此整数 histogram keys 在落盘变成字符串后仍可从冻结
JSON 独立重算，hash 对 JSON round trip 稳定。

~~~powershell
python -B "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.general_cancellation_counterexample\CodexAIGC.enumerate_general_cancellation.py" --check-only
python -B "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.general_cancellation_counterexample\CodexAIGC.verify_general_cancellation_independent.py" --check-only
~~~

两条命令都必须打印 `PASS` 和同一个 comparison hash。第一条不会覆盖证书，而会
加载冻结主证书，逐字段比较完整 canonical payload，并自动复核 comparison 与主数学
payload 两个自哈希。第二条读取冻结主证书但不导入主代码；它除 comparison payload
外还逐条核对完整 orbit records、分解 witnesses、全部 stabilization map rows 与空的
counterexample 列表，并核对冻结的独立证书。

## 8. 严格边界与下一步

本包的零结果只说明：在已列 target profiles 及其已列 profile splits 上，未出现
反例。它不覆盖：

1. \((2,2,2,5)\)；
2. 含两个或更多 degree-one generators 的其他 mixed profiles；其中
   \((1,1,3)\) 不在本窗口重算，但关联独立包
   `CodexAIGC.f2_113_classification` 已精确完成该 profile，并核验 17 个有限稳定化
   映射；本包的证明与 replay 不依赖该关联包；
3. 含 degree one 的四生成元 profiles；
4. 权重大于 5、总生成元数大于 4，或 \(\mathbf F_2\) 以外的域；
5. quasi-isomorphism、稳定 tame equivalence 或其他弱于 strict DG-isomorphism
   的关系。

因此当前没有可交付的显式 \(A,B,C\) cancellation 反例证书。下一优先边界是把
方程分层方法扩展到其余含至少两个 degree-one generators 的 mixed profiles，并用
tensor-radical/flattening 不变量处理 \((2,2,2,5)\) 的 3 维 cubic-tensor
stabilization。
