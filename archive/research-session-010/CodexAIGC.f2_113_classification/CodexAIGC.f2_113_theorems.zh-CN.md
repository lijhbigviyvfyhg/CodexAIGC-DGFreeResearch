# 生成元权重 \((1,1,3)\) 的 \(\mathbf F_2\) 严格 DG 分类

日期：2026-08-26  
范围：只讨论 \(\mathbf F_2\) 上、生成元权重为 \((1,1,3)\) 的 connected graded 自由结合代数，以及保持次数和单位的严格 DG 代数同构。

## 0. 结论等级

- **PROVED（结构定理）**：微分的一般形、\(d^2=0\) 的等价方程、完整分次自同构群，以及用有序 characters 和非幺 bar/Hochschild \(HH^4\) 表示同构类的商空间。
- **COMPUTED-EXACT（有限枚举定理）**：raw square-zero 微分数、全部严格同构轨道、稳定子、Burnside 证书、该 profile 内的全部 proper-profile coproduct 分解，以及明确的 17 个 cancellation 稳定化映射。
- **OPEN**：这些有限数字不推出任意 profile 的 Krull--Schmidt 唯一性或 cancellation；本报告也不声称一般域或更高权重的完整分类。

## 1. 定义与记号

令
\[
A=T(U\oplus \mathbf F_2z),\qquad U=\mathbf F_2x\oplus\mathbf F_2y,
\qquad |x|=|y|=1,\quad |z|=3.
\]
微分采用上同调次数约定 \(|d|=1\)，并满足 graded Leibniz 公式。这里“严格同构”指保持单位与内部次数且与微分交换的代数同构。

对 \(q:U\to U^{\otimes2}\)，把它延拓为 \(T(U)\) 上的导子仍记为 \(d_q\)。若 \(L,R\in U\)，则 \(L^{\otimes2}\) 简写为 \(L^2\)，\(R^{\otimes2}\) 同理。

## 2. 一般微分与参数空间

权重词空间为
\[
A^2=U^{\otimes2},\qquad
A^4=U^{\otimes4}\oplus Uz\oplus zU.
\]
所以每个次数 \(+1\) 导子唯一写成
\[
d(u)=q(u)\quad(u\in U),\qquad
d(z)=\tau+Lz+zR,
\]
其中
\[
q\in\operatorname{Hom}(U,U^{\otimes2}),\quad
\tau\in U^{\otimes4},\quad L,R\in U.
\]
参数位数为
\[
\underbrace{8}_{q}+\underbrace{16}_{\tau}
+\underbrace{2}_{L}+\underbrace{2}_{R}=28,
\]
故未加方程前共有 \(2^{28}=268\,435\,456\) 个候选导子。

### 方程槽而非独立方程数

\[
A^3=U^{\otimes3}\oplus\mathbf F_2z,
\]
所以 \(d^2x,d^2y\) 各有 9 个 weighted-word 槽；它们的两个 \(z\)-槽恒为零。又
\[
A^5=U^{\otimes5}\oplus U^{\otimes2}z\oplus UzU\oplus zU^{\otimes2}
\]
的维数为 \(32+4+4+4=44\)。其中四个 \(UzU\)-槽恒为零。因此总槽数是
\[
2\cdot9+44=62,
\]
非零形式多项式为
\[
16\text{（coassociativity）}+32\text{（}\delta_4\tau\text{）}
+4+4\text{（左右 character）}=56.
\]
这里 62 和 56 都不是线性独立标量约束的数目；它们分别是 weighted-word 槽数和非零 ANF 方程数。

## 3. \(d^2=0\) 与非幺 \(HH^4\)

### 3.1 有序 characters

令 \(B=U^\vee\)，并令 \(q^\vee:B\otimes B\to B\) 为乘法。\(q\) coassociative 当且仅当 \(B\) 是有限维结合代数；这里不要求单位，也不自动交换。

向量 \(L,R\in U=B^\vee\) 分别定义线性泛函
\[
\chi_L(a)=a(L),\qquad \chi_R(a)=a(R).
\]
它们是允许零映射的非幺代数 characters，当且仅当
\[
q(L)=L^2,\qquad q(R)=R^2.
\]
左右命名由 \(d(z)=\tau+Lz+zR\) 固定：\(L\) 给系数模的左作用，\(R\) 给右作用。

### 3.2 非幺 Hochschild/bar 微分

令
\[
C^n=\operatorname{Hom}(B^{\otimes n},
{}_{\chi_L}\mathbf F_2{}_{\chi_R})\cong U^{\otimes n}.
\]
由于特征为 2，通常 Hochschild 微分中的交错负号全部等于正号：
\[
\begin{aligned}
(\delta_nf)(a_1,\ldots,a_{n+1})={}&
\chi_L(a_1)f(a_2,\ldots,a_{n+1})\\
&+\sum_{i=1}^{n}f(a_1,\ldots,a_ia_{i+1},\ldots,a_{n+1})\\
&+f(a_1,\ldots,a_n)\chi_R(a_{n+1}).
\end{aligned}
\]
在张量表示中，
\[
\delta_nf=L\otimes f+
\sum_{i=1}^{n}(1^{\otimes(i-1)}\otimes q\otimes
1^{\otimes(n-i)})(f)+f\otimes R.
\]
在 \(q\) coassociative 且 \(L,R\) 为 characters 时，\(\delta_{n+1}\delta_n=0\)。这里采用的是非幺 bar/Hochschild 复形，不把 \(B\) 偷换成带单位代数。

### 3.3 平方零方程

逐项使用 Leibniz 公式得到
\[
d^2|_U=0\iff(q\otimes1)q=(1\otimes q)q.
\]
而在 \(d^2z\) 中，混合项 \(LzR\) 出现两次并在 \(\mathbf F_2\) 中相消，因此
\[
d^2z=
\delta_4\tau+(q(L)+L^2)z+z(q(R)+R^2).
\]
于是
\[
\boxed{
d^2=0\iff
\begin{cases}
q\text{ coassociative},\\
q(L)=L^2,\\
q(R)=R^2,\\
\delta_4\tau=0.
\end{cases}}
\]

## 4. 完整分次自同构群与 \(HH^4\) 商

每个分次代数自同构唯一形如
\[
\phi_{P,h}(u)=P(u),\qquad
\phi_{P,h}(z)=z+h,
\]
其中 \(P\in GL_2(\mathbf F_2)\)，\(h\in U^{\otimes3}\)。这是完整群：次数 1 中没有可加的 decomposable 项，而次数 3 的唯一 indecomposable 生成元在 \(\mathbf F_2^\times=\{1\}\) 下只能取系数 1。

按函数复合，群律为
\[
(P,h)(Q,k)=(PQ,\ h+P^{\otimes3}k).
\]
故
\[
|\operatorname{Aut}_{\mathrm{gr}}A|=|GL_2(\mathbf F_2)|\,2^8=6\cdot256=1536.
\]

若只作平移 \(z'=z+h\)，则
\[
\tau'=\tau+d_qh+Lh+hR=\tau+\delta_3h.
\]
因此固定 \((q,L,R)\) 后，平移商正是
\[
HH^4_{\mathrm{nu}}
\bigl(B,{}_{\chi_L}\mathbf F_2{}_{\chi_R}\bigr)
=\ker(\delta_4:C^4\to C^5)/
\operatorname{im}(\delta_3:C^3\to C^4).
\]
注意次数是 \(HH^4\)，不是 \(HH^3\)：\(\tau\) 是四张量，三次张量 \(h\) 只提供四阶 coboundary。

### 结构分类定理

严格 DG 同构类与下列有限集合自然一一对应：
\[
\boxed{
\left\{(q,\chi_L,\chi_R,[\tau]):
q\text{ coassociative},\ [\tau]\in HH^4_{\mathrm{nu}}
(B,{}_{\chi_L}\mathbf F_2{}_{\chi_R})\right\}/GL_2(\mathbf F_2).
}
\]
这里 \(GL_2\) 同时搬运 \(q,L,R\) 和 \([\tau]\)。这不是只按 cohomology 维数分类；实际枚举保留了完整 \(GL_2\) 作用。

## 5. 精确枚举结果

主实现首先枚举 28 个 based coassociative \(q\)，再枚举所有有序 character 对和相应的 \(\ker\delta_4/\operatorname{im}\delta_3\)。结果为：

| 量 | 精确值 |
|---|---:|
| based coassociative \(q\) | 28 |
| \(q/GL_2\) 类型 | 8 |
| based 有序 \((L,R)\) blocks | 106 |
| raw square-zero 微分 | 70,432 |
| 先除 \(z\)-平移后的对象 | 65,656 |
| 完整严格 DG 同构类 | **11,098** |

106 个 block 的维数分布为：

| 维数 | block 数 |
|---|---:|
| \(\dim Z^4=4,5,6,16\) | 6, 48, 51, 1 |
| \(\dim B^4=0,4,5,6\) | 1, 6, 63, 36 |
| \(\dim HH^4=0,1,16\) | 90, 15, 1 |

特别地，\(q=L=R=0\) 时所有 \(\delta_n\) 都为零，故 \(HH^4\cong U^{\otimes4}\) 有 16 维；这一 block 单独贡献 65,536 个平移商对象和 11,072 个最终轨道。

### 8 个 \(q\)-类型

| 类型 | \((d x,d y)\) | 代表处 characters | raw 贡献 | 平移商对象 | 最终 DG 轨道 |
|---:|---|---|---:|---:|---:|
| 0 | \((0,0)\) | \(0\) | 65,536 | 65,536 | 11,072 |
| 1 | \((xx,0)\) | \(0,x\) | 1,152 | 30 | 5 |
| 2 | \((yy,0)\) | \(0\) | 192 | 6 | 2 |
| 3 | \((xx,xy)\) | \(0,x\) | 528 | 12 | 4 |
| 4 | \((xx,yx)\) | \(0,x\) | 528 | 12 | 4 |
| 5 | \((xx,xy+yx)\) | \(0,x\) | 1,152 | 30 | 5 |
| 6 | \((xy+yx+yy,xx+xy+yx)\) | \(0\) | 192 | 3 | 1 |
| 7 | \((xx,yy)\) | \(0,x,y\) | 1,152 | 27 | 5 |

### 轨道与稳定子证书

| raw 轨道大小 | 1 | 2 | 3 | 6 | 48 | 96 | 192 | 384 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 轨道个数 | 8 | 28 | 248 | 10,788 | 2 | 4 | 17 | 3 |

等价的完整稳定子阶分布为
\[
4^3,\ 8^{17},\ 16^4,\ 32^2,\ 256^{10788},\
512^{248},\ 768^{28},\ 1536^8,
\]
其中指数表示具有该稳定子阶的轨道个数。轨道大小加权和是 70,432。

对 1,536 个群元素逐个算不动点，得到
\[
\sum_{g}|\operatorname{Fix}(g)|=17\,046\,528
=1536\cdot11\,098,
\]
与直接轨道枚举一致。分类 JSON 为每个轨道保存 canonical code、\(q,L,R,\tau\)、\(Z^4/B^4/HH^4\) 维数、\(GL_2\) 类稳定子、平移核、完整稳定子与完整轨道大小。

## 6. Coproduct、递归原子与 cancellation 窗口

这里的 coproduct 位于 connected graded 自由结合 DG 代数及严格 DG 映射的范畴中；底层代数是自由积
\[
T(V_1)*T(V_2)\cong T(V_1\oplus V_2),
\]
微分在两组生成元上分别给定。

profile \((1,1,3)\) 的全部 proper 分拆（忽略交换因子次序）只有
\[
(1,1)+(3),\qquad (1)+(1,3).
\]
因子轨道数为
\[
\#(1)=2,\quad \#(3)=1,\quad \#(1,1)=8,\quad \#(1,3)=6.
\]
枚举全部因子配对后得到 20 个 block witnesses；在目标分类中它们合并为 16 个可分解轨道。因此：
\[
\boxed{16\text{ 个可分解轨道},\qquad 11\,082\text{ 个原子轨道}.}
\]
继续递归分解 proper-profile 因子后，16 个可分解轨道都只有一个原子因子多重集；有些轨道有多个直接分拆 witness，但没有原子多重集歧义。

### 有限 cancellation 检查

在总 profile 固定为 \((1,1,3)\) 时，完整检查了 17 个稳定化映射：

- \((1,1)\) 随唯一的 \((3)\) 稳定化：1 个映射；
- \((3)\) 随 8 个 \((1,1)\) 类分别稳定化：8 个映射；
- \((1)\) 随 6 个 \((1,3)\) 类分别稳定化：6 个映射；
- \((1,3)\) 随 2 个 \((1)\) 类分别稳定化：2 个映射。

每个映射在相应有限轨道集合上都单射，故此窗口内 cancellation 反例数为 0。这个结论严格限制在上述 17 个映射；它不外推一般 cancellation 定理。

## 7. 独立核验与证书边界

主实现用 bitset 线性代数和 \(q+\)ordered characters\(+HH^4\) 商枚举。独立 verifier **不 import 主实现**，而是用 `frozenset` 表示 \(\mathbf F_2\) 非交换词多项式，直接执行 graded Leibniz、literal \(d^2\)、literal 代换和群作用。

独立 verifier 已逐项完成：

- literal 检查全部 70,432 个 square-zero 状态；
- 对有效状态求值全部 62 条 ANF 槽，共 4,366,784 次；
- 交叉核对 65,656 个平移商对象和 11,098 个轨道；
- 交叉核对 1,536 个群元素的 Burnside 不动点数；
- literal 检查 2,359,296 个群律有序对；
- 独立重算 16/11,082/0 的 coproduct--原子--歧义数字及 17 个 cancellation 映射。

主分类全局证书：
`e5651e9c5da60ecdb18d6786a12a7011caf45769d6568e5f8610a0e419028ce3`。

独立核验证书：
`29620ab2f94843c476e9bfb6de8f52777496e2e4d44f8576a4a6c3182a0608a6`。

## 8. 开放边界

1. 本 profile 的枚举是完整的，但没有枚举任意一般域上的 minimal 层。
2. 这里观察到的递归原子多重集唯一性只覆盖 \((1,1,3)\) 及其 proper 因子窗口。
3. cancellation 的 0 反例结论只覆盖明确列出的 17 个稳定化映射。
4. 更高 profile 中分次自同构群会包含更多非线性三角项，不能直接把本表外推。
