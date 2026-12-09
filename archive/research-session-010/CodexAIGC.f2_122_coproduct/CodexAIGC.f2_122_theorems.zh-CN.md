# F₂ 上 profile (1,2,2) 的严格分类证书

## 0. 约定与结论类型

令
\[
A=(T(x,y,z),d)=\mathbb F_2\langle x,y,z\rangle,
\qquad |x|=1,\quad |y|=|z|=2,
\]
其中 (d) 是次数 (+1) 的 cochain 微分。本文中的“同构”始终指保持次数、单位和微分的 **严格 DG-代数同构**；没有把 quasi-isomorphism 合并进来。

下文把结构论证标为 **proved**，把有限集合上的机器穷举标为 **computed-exact**。所有 computed-exact 结果均由两个不互相 import、使用不同多项式表示的程序复核。

## 1. 参数空间和完整自同构群（proved）

加权自由词空间为
\[
T^2=\langle x^2,y,z\rangle,
\qquad
T^3=\langle x^3,xy,xz,yx,zx\rangle,
\]
而 (T^4) 的有序基是
\[
x^4,x^2y,x^2z,xyx,xzx,yx^2,y^2,yz,zx^2,zy,z^2.
\]
因此任意次数 (+1) 的导子由
\[
\begin{aligned}
d(x)&=a_{xx}x^2+a_y y+a_z z,\\
d(y)&=b_{xxx}x^3+b_{xy}xy+b_{xz}xz+b_{yx}yx+b_{zx}zx,\\
d(z)&=c_{xxx}x^3+c_{xy}xy+c_{xz}xz+c_{yx}yx+c_{zx}zx
\end{aligned}
\]
唯一确定，共有 (3+5+5=13) 个二进制参数，即 8192 个原始候选。

**完整自同构群命题。** 每个保持次数的自由代数自同构恰有形式
\[
\phi(x)=x,\qquad
\binom{\phi(y)}{\phi(z)}
=P\binom y z+\binom{s x^2}{t x^2},
\]
其中 (P\in GL_2(\mathbb F_2))，(s,t\in\mathbb F_2)。故群为
\[
GL_2(\mathbb F_2)\ltimes\mathbb F_2^2
\]
并且阶为 (6\cdot4=24)。

**证明。** 次数 1 部分只有 (mathbb F_2x)，所以可逆映射必须固定 (x)。次数 2 部分只有 (x^2,y,z)，其中 (x^2) 是可分解词；在 indecomposables (Q(A)=A_+/(A_+)^2) 上，(y,z) 的像必须给出可逆的 (2\times2) 矩阵。于是只可能出现上述两个 (x^2) 三角平移。反过来，可逆的 (P) 与任意两个平移确实给出三角自由代数自同构，其逆仍有相同形式。证毕。

因此严格 DG-同构类就是 square-zero 参数点在作用
\[
d\longmapsto\phi d\phi^{-1}
\]
下的轨道；这里没有遗漏任何非线性分次自同构。

## 2. (d^2=0) 方程和精确轨道（computed-exact）

因为 (d^2) 是次数 2 的导子，所以只需在 (x,y,z) 上检查。(d^2(x)in T^3) 提供 5 个自由词系数，(d^2(y),d^2(z)in T^4) 各提供 11 个，共 27 个系数槽。主程序符号展开得到 27 个非零且形式互异的二次方程；逐一代入全部 8192 个参数点验证了这些方程的公共零点与直接计算 (d^2=0) 完全相同。独立程序把每个系数函数编码为 8192 位真值表，也得到 27 个非零且互异的函数。

精确结果为：

- square-zero 微分：128 个；
- 严格 DG-同构类：18 个；
- orbit-size 分布：({1:3,,3:3,,4:2,,6:4,,12:5,,24:1})；
- Burnside 定点和：(432=24\times18)；
- indecomposables 上线性微分 (d_Q) 的秩分层：原始点为 (116+12)，轨道为 (17+1)，分别对应秩 0 与秩 1。

下表给出完整的一组轨道代表。整数 state 的位序依次为
\[
a_{xx},a_y,a_z,b_{xxx},b_{xy},b_{xz},b_{yx},b_{zx},
c_{xxx},c_{xy},c_{xz},c_{yx},c_{zx}.
\]

| state | (d(x)) | (d(y)) | (d(z)) | 轨道大小 | coproduct 性质 |
|---:|---|---|---|---:|---|
| 0 | 0 | 0 | 0 | 1 | decomposable |
| 1 | (x^2) | 0 | 0 | 1 | decomposable |
| 2 | (y) | 0 | 0 | 12 | decomposable |
| 8 | 0 | (x^3) | 0 | 3 | decomposable |
| 17 | (x^2) | (xy) | 0 | 12 | decomposable |
| 32 | 0 | (xz) | 0 | 6 | indecomposable |
| 65 | (x^2) | (yx) | 0 | 12 | decomposable |
| 81 | (x^2) | (xy+yx) | 0 | 6 | decomposable |
| 128 | 0 | (zx) | 0 | 6 | indecomposable |
| 160 | 0 | (xz+zx) | 0 | 3 | indecomposable |
| 168 | 0 | (x^3+xz+zx) | 0 | 3 | indecomposable |
| 416 | 0 | (xz+zx) | (x^3) | 6 | indecomposable |
| 1041 | (x^2) | (xy) | (xz) | 4 | indecomposable |
| 1089 | (x^2) | (yx) | (xz) | 24 | indecomposable |
| 1105 | (x^2) | (xy+yx) | (xz) | 12 | indecomposable |
| 4161 | (x^2) | (yx) | (zx) | 4 | indecomposable |
| 4177 | (x^2) | (xy+yx) | (zx) | 12 | indecomposable |
| 5201 | (x^2) | (xy+yx) | (xz+zx) | 1 | indecomposable |

## 3. Coproduct 穷尽性（proved + computed-exact）

若 ((T(V),d_V)) 与 ((T(W),d_W)) 是 connected tensor DG-代数，则它们在增广 DG-代数范畴中的 coproduct 是
\[
(T(V\oplus W),d_V*d_W),
\]
其中 block differential 在 (V,W) 上分别等于原微分。理由是自由代数的映射由生成元映射唯一确定，而两个 DG 映射恰好拼成 (V\oplus W) 上与微分相容的线性映射。这同时证明生成元 profile 在 coproduct 下相加。

因此 profile ((1,2,2)) 的非平凡无序二分只有
\[
(1)+(2,2),\qquad (1,2)+(2).
\]
逐个分类较小 profile 得到：

| profile | square-zero 参数点 | 严格 DG-同构类 | 进一步可分解类 |
|---|---:|---:|---:|
| (1) | 2 | 2 | 0 |
| (2) | 1 | 1 | 0 |
| (2,2) | 1 | 1 | 1 |
| (1,2) | 10 | 7 | 2 |

profile ((1,2)) 的 7 个代表是 (0,1,2,8,17,65,81)；前两个分别分解为两种 profile (1) 原子与唯一 profile (2) 原子的 coproduct，其余五个是原子。将所有较小因子做 block differential，再投到 18 个目标轨道，得到 9 个 block witnesses、恰好 7 个 decomposable 目标轨道
\[
0,1,2,8,17,65,81
\]
以及 11 个 indecomposable 目标轨道。因为上面的 profile 二分已经穷尽，这不是启发式判定。

递归展开所有因子后，7 个可分解目标轨道各自只有一个原子多重集；在这个有限 profile 内没有 unique-factorization 歧义。此结论只针对这里穷尽的 18 个严格 DG-同构类。

## 4. 有界 cancellation 结论（computed-exact，不外推）

考虑
\[
A*C\cong B*C
\]
且两边总生成元 profile 都恰为 ((1,2,2))，其中 (A,B,C) 非空。profile 加法迫使 (A,B) 具有相同 profile。所有可能的公共因子 profile 为 ((1),(2),(1,2),(2,2))：

- (C) 为 ((1)) 时，余 profile ((2,2)) 只有一个类，故无可比较的 (A\not\cong B)；
- (C) 为 ((2)) 时，7 个 ((1,2)) 类稳定到 7 个互异目标代表 (0,1,2,8,17,65,81)；
- (C) 为 ((1,2)) 时，余 profile ((2)) 只有一个类；
- (C) 为 ((2,2)) 时，两个 ((1)) 类稳定到互异目标代表 (0,1)。

所以在这个**总 profile 固定为 (1,2,2) 的有限范围**内，cancellation 反例数为 0。这里绝不声称任意 weighted DG free algebra 的 cancellation 定理；更大 profile 中三角自同构可能混合 block generators，仍需另行搜索或证明不变量。

## 5. 双实现证书

主程序使用按加权次数编号的整数 bit-mask 多项式；独立程序使用 literal words 的 `frozenset`，加法用对称差、乘法用字词拼接，且不 import 主程序。独立程序额外完成：

- 对 8192 个状态和每个 (24^2=576) 有序群元素对检查作用律；
- 检查群封闭性和每个元素的唯一双侧逆；
- 比较 square-zero 数、18 个轨道代表、代表顺序下的轨道大小、Burnside 定点数多重集、较小 profile 代表、可分解代表、原子签名与 cancellation 数；
- 上述比较全部通过。

## 6. 结果评级与开放边界

| 编号 | 状态 | 结果 | 重要性 | 与当前任务相关度 |
|---|---|---|---:|---:|
| S122-1 | proved | 完整三角自同构群阶 24 | 5/5 | 5/5 |
| C122-1 | computed-exact, dual-verified | 128 个微分、18 个严格 DG-同构类 | 5/5 | 5/5 |
| C122-2 | computed-exact, dual-verified | 7 decomposable、11 indecomposable、原子歧义 0 | 5/5 | 5/5 |
| C122-3 | computed-exact, bounded | 总 profile (1,2,2) 内 cancellation 反例 0 | 4/5 | 5/5 |
| O122-1 | open | 任意 weighted profile 的 cancellation / Krull–Schmidt | 5/5 | 5/5 |
| O122-2 | open | 上述严格同构分类压缩为概念性不变量 | 4/5 | 5/5 |
| O122-3 | open | quasi-isomorphism 分类及其与严格分类的关系 | 4/5 | 4/5 |

全部 27 个方程、24 个群元素、18 个代表和稳定映射见同目录 JSON 文件；复现命令和 SHA-256 见 manifest。
