# (1,1,2) 零乘法块的 coproduct 判据

## 1. 定位与结论

设 \(k\) 为任意域，

\[
A_\tau=\bigl(T(x,y,z),d\bigr),\qquad
|x|=|y|=1,\quad |z|=2,
\]

并假设它位于 minimal 零乘法块：

\[
dx=dy=0,\qquad dz=\tau\in V^{\otimes3},\qquad
V=kx\oplus ky.
\]

则有一个与域和特征无关的精确判据：

> **定理 1.1.** \(A_\tau\) 是两个非平凡 connected DG free algebra
> 的 coproduct，当且仅当
>
> \[
> \tau=0,
> \quad\text{或存在一维子空间 }L\subset V\text{ 使 }\tau\in L^{\otimes3}.
> \]
>
> 非零时，这等价于 \(\tau=c\,v^{\otimes3}\)，其中
> \(c\in k^\times,\ 0\ne v\in V\)。在严格 DG 同构意义下，零张量和
> 非零纯立方各形成一个轨道。因此这个零乘法块恰有两个可分解轨道。

特别地，当前零块的 contraction matrix \(W_\tau\) 若秩为一或二，
则 \(A_\tau\) 必为 coproduct-不可分解。秩零只是必要条件，不是充分
条件：一般 binary cubic 并不是纯立方。

### 评级

| 结果 | 重要性 | 相关性 | 状态 |
|---|---:|---:|---|
| 零块可分解当且仅当零或纯立方 | 5/5 | 5/5 | 已证明 |
| rank(W)>0 自动不可分解 | 5/5 | 5/5 | 已证明 |
| 零块可分解严格轨道恰有两个 | 4/5 | 5/5 | 已证明并由有限域精确回归 |
| 整个 weighted free-product monoid 的 cancellation | 5/5 | 5/5 | **OPEN** |

## 2. 证明

自由代数的 indecomposables 为

\[
Q(A)=A_+/(A_+)^2.
\]

DG free product 把 indecomposables 作分次直和。因此任一非平凡
coproduct 分解必须把生成元 profile \((1,1,2)\) 分成 proper profiles。
忽略因子次序并允许继续细分，只有两种基本分割：

\[
(1)+(1,2),\qquad (1,1)+(2).
\]

对第一种分割，含 \(z\) 的因子只有一条 degree-one 生成线 \(L\)。
必须同时处理 weight-three 中含 degree-two 生成元的词。设该因子的
生成元为 \(v,w\)，并设分解同构把它们送到

\[
v\longmapsto \ell\in L,\qquad
w\longmapsto \gamma z+h(x,y),\qquad \gamma\ne0.
\]

一般的 weight-three 微分应写成

\[
dw=a v^3+bvw+cwv.
\]

目标零块中 \(d\ell=dh=0\)，且
\(d(\gamma z+h)=\gamma\tau\) 不含 \(z\)。另一方面，链映射等式
右边的后两项分别含线性独立的自由词
\(b\gamma\,\ell z\) 与 \(c\gamma\,z\ell\)。因此
\(b=c=0\)，继而 \(\gamma\tau=a\ell^3\)，所以
\(\tau\in L^{\otimes3}\)。对第二种分割，含 \(z\) 的因子没有
degree-one 生成元，因此没有 weight-three 词，只能有 \(dz=0\)。

反过来，若 \(\tau\in L^{\otimes3}\)，取任意补线 \(V=L\oplus L'\)，
则

\[
A_\tau\cong T(L') * T(L\oplus kz)
\]

且微分逐因子定义。若 \(\tau=0\)，也可用 \((1,1)+(2)\) 分割。
这证明了充要性。

在零乘法块中，三角换元 \(z\mapsto\gamma z+h(x,y)\) 满足 \(dh=0\)，
所以只把 \(\tau\) 乘以非零标量；\(\operatorname{GL}(V)\) 则把纯立方
送到纯立方。\(\operatorname{GL}(V)\) 对非零向量传递，而 \(z\) 的
独立标度吸收系数 \(c\)，故非零纯立方只有一个严格轨道，另一个轨道
是零张量。

最后，纯立方张量在任意两个 slots 交换下均不变，所以两个 alternating
wedge contractions 都为零，即 \(W_\tau=0\)。于是
\(\operatorname{rank}(W)=1,2\) 的张量不可能可分解。

## 3. 与 rank 分层及 binary cubic 边界的关系

这个判据把尚在推进的无限域边界与 coproduct 精确连接起来：

- 已完成的 \(\operatorname{rank}(W)=2\) 仿射四维商全部由不可分解对象组成；
- \(\operatorname{rank}(W)=1\) 的 generic 与 degenerate strata 也全部不可分解；
- 只有 \(\operatorname{rank}(W)=0\) 的 symmetric/divided-cubic 层可能
  可分解，其中可分解点恰为 Veronese 曲线
  \(\{[v^{\otimes3}]\}\) 及其仿射锥顶点零张量；
- 在 \(\operatorname{char}(k)\ne3\) 的通常 binary-cubic 坐标中，
  有三重根等价于位于这条纯立方轨道上。其余重根型和 separable 型
  仍是 coproduct-不可分解的；特征三不能把 mixed divided-power
  坐标无损地当作通常 polynomial coefficients。

这里说的是 tensor 的 diagonal \(\operatorname{GL}_2\) 换基加 \(z\)
的独立总体标度，不是 \(\operatorname{GL}_2^3\) 的三套独立换基。

## 4. 有限域后果与回归

在 \(\mathbf F_q\) 上，每条 \(V\) 中的线贡献 \(q-1\) 个非零张量，
不同线的 \(L^{\otimes3}\setminus\{0\}\) 不相交。因此可分解张量点数为

\[
1+(q+1)(q-1)=q^2,
\]

但在严格 DG 同构下仍只有零与非零两个轨道。

验证器对 \(q=2,3,5,7\) 精确检查：

1. 纯立方集合大小为 \(q^2\)；
2. \(\operatorname{GL}_2(\mathbf F_q)\times\mathbf F_q^\times\) 保持该集合；
3. 所有非零纯立方确实构成单一轨道；
4. 每个纯立方的 contraction rank 为零；
5. 冻结的完整 \(\mathbf F_2\) coproduct 枚举中，零乘法块可分解代表
   恰为 \(dz=0\) 与 \(dz=x^3\)。

运行：

    python -B .\CodexAIGC.verify_zero_block_coproduct.py --check-only

## 5. 结论边界

本结果只分类 profile \((1,1,2)\) 的 **minimal 零乘法块** 是否可分解。
它没有证明：

1. 七个非零二维代数块的完整无限域 factorization 判据；
2. 非 minimal 两类与任意外部因子的 cancellation；
3. weighted DG free algebras 的一般 Krull--Schmidt 或 cancellation；
4. binary cubic 全部轨道的任意域分类。

这些仍需分别处理，不能由“零块只有两个可分解轨道”外推。
