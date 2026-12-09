# 特征三的零乘法 rank-one 完整分类

## 1. 结论

设 \(k\) 为任意特征三的域。在 minimal 零乘法块

\[
dx=dy=0,\qquad dz=\tau\in V^{\otimes3},\qquad \dim V=2
\]

中，考虑 \(\operatorname{rank}(W_\tau)=1\) 的层。写

\[
W_\tau=u\otimes r,\qquad [r]=[r_0:r_1]\in\mathbf P^1(k).
\]

行方向 \([r]\) 是严格轨道不变量。把 \(u\) 归一为 \(e_0\)，并在
\(r_0\ne0\) 图写 \(r=(1,t)\)。令

\[
d=1+t.
\]

则整个 rank-one 层在任意特征三域上可由下列互斥层完整分类：

| 条件 | 完备的 \(P(k)\)-轨道参数 | 正规形 |
|---|---|---|
| \(E\ne0,\ K\ne0\) | \((I,J)\in k\times k^\times\) | \((A,B,C,E)=(1,I,0,J)\) |
| \(E\ne0,\ K=0\) | \(I\in k,\ [E]\in k^\times/(k^\times)^2\) | \((0,I,0,E)\) |
| \(E=0,\ C\ne0\) | \(H\in k\) | \((H,0,1,0)\) |
| \(E=C=0,\ d\ne0\) | \(B\in k\) | \((0,B,0,0)\) |
| \(E=C=d=0,\ A=0\) | \(B\in k\) | \((0,B,0,0)\) |
| \(E=C=d=0,\ A\ne0\) | \(B\in k\) | \((1,B,0,0)\) |

这里

\[
I=B-\frac{C^2}{E},\qquad
K=A+d\frac{C}{E}-\frac{C^3}{E^2},\qquad
J=K^2E,\qquad
H=AC-dB.
\]

因此，先前开放的“特征三 rank-one 替代坐标”现在已经完整解决；
剩余的小特征边界只在 rank zero 的 divided-cubic 层。

### 评级

| 结果 | 重要性 | 相关性 | 状态 |
|---|---:|---:|---|
| 任意特征三域的 rank-one 全分层 | 5/5 | 5/5 | 已证明 |
| 特殊行方向 \(r_0+r_1=0\) | 5/5 | 5/5 | 已证明 |
| 全有限特征三域的 rank-one 轨道数 | 5/5 | 5/5 | 已证明 |
| 特征三 rank-zero 的任意非完美域分类 | 4/5 | 5/5 | **OPEN** |

## 2. 不使用 \(1/3\) 的八坐标切片

记 tensor 坐标的词序为

\[
000,001,010,011,100,101,110,111.
\]

两组 alternating contractions 为

\[
W_\tau=
\begin{pmatrix}
\tau_{001}-\tau_{010}&\tau_{001}-\tau_{100}\\
\tau_{101}-\tau_{110}&\tau_{011}-\tau_{110}
\end{pmatrix}.
\]

固定

\[
W_\tau=
\begin{pmatrix}r_0&r_1\\0&0\end{pmatrix}
\]

以后，完全不需要 binary-cubic 直和分解。直接取仿射坐标

\[
\tau(A,B,C,E;r_0,r_1)
=
(A,B,B-r_0,C,B-r_1,C,C,E).
\]

在第一行图 \(r=(1,t)\) 中，固定 \(W\) 的群为

\[
P=\left\{
\begin{pmatrix}1&a\\0&b\end{pmatrix}
:a\in k,\ b\in k^\times
\right\}.
\]

有效 tensor 作用是

\[
\rho(h)\tau=(\det h)^{-1}h^{\otimes3}\tau.
\]

逐坐标展开并在特征三化简，得到

\[
\begin{aligned}
A'&=b^{-1}\bigl(A-da+a^3E\bigr),\\
B'&=B-aC+a^2E,\\
C'&=b(C+aE),\\
E'&=b^2E.
\end{aligned}
\]

这里额外的仿射项 \(-da\) 正是特征三中不可用半单
binary-cubic splitting 的痕迹；若错误地把旧公式直接模三，会漏掉
特殊行方向。

## 3. 各层正规化与稳定子

### 3.1 \(E\ne0\)

取 \(a=-C/E\) 得 \(C'=0\)，并得到

\[
(A,B,C,E)\longmapsto(K,I,0,E).
\]

保持 \(C=0\) 强迫 \(a=0\)，剩余作用为

\[
(K,I,E)\longmapsto(K/b,I,b^2E).
\]

若 \(K\ne0\)，取 \(b=K\) 得唯一正规形 \((1,I,0,J)\)，稳定子平凡。
若 \(K=0\)，严格 \(k\)-点轨道由 \(I\) 与 \(E\) 的平方类参数化，
稳定子群概形为 \(\mu_2\)。在特征三中 \(\mu_2\) 是 étale 的。

### 3.2 \(E=0,\ C\ne0\)

取

\[
a=B/C,\qquad b=C^{-1}
\]

得到唯一正规形

\[
(H,0,1,0),\qquad H=AC-dB.
\]

保持该正规形强迫 \(a=0,b=1\)，所以作用自由。

### 3.3 \(E=C=0,\ d\ne0\)

此时 \(B'=B\)，而

\[
A'=b^{-1}(A-da).
\]

取 \(a=A/d\) 得正规形 \((0,B,0,0)\)。其稳定子为
\(a=0,\ b\in\mathbb G_m\)。

### 3.4 特殊行 \(d=0\)

当且仅当

\[
[r_0:r_1]=[1:-1]
\]

时 \(d=0\)。在 \(E=C=0\) 上作用退化成

\[
A'=A/b,\qquad B'=B,
\]

而 \(a\) 完全不出现。因此每个固定 \(B\) 分成两个 strict 轨道：

- \(A=0\)，稳定子为整个 \(P\)；
- \(A\ne0\)，归一成 \(A=1\)，稳定子为 \(\mathbb G_a\)。

仿射 GIT 商会把非零 \(A\) 轨道的闭包与 \(A=0\) 合并，所以这里的
两个 strict 轨道不能被一个普通仿射商点集忠实表示。

## 4. 两个行图的粘合

在另一图写 \(r=(s,1)\)，重叠处 \(s=t^{-1}\)。取 lift

\[
h=\operatorname{diag}(t^{-1},1).
\]

八坐标直接给出

\[
A_1=t^{-2}A_0,\qquad
B_1=t^{-1}B_0,\qquad
C_1=C_0,\qquad
E_1=tE_0.
\]

又有

\[
d_1=t^{-1}d_0,
\]

所以

\[
I_1=t^{-1}I_0,\qquad
K_1=t^{-2}K_0,\qquad
J_1=t^{-3}J_0,\qquad
H_1=t^{-2}H_0.
\]

特别地，\(d=0\) 定义的是 \(\mathbf P^1\) 上一个全局良定义的特殊点，
不是第一张图的坐标假象。

## 5. 有限域闭式与完整 \(\mathbf F_3\) 核验

令 \(q=3^m\)。有限奇特征域有两个非零平方类。对一个普通行方向
\(d\ne0\)，上述四层轨道数为

\[
q(q-1)+2q+q+q=q^2+3q.
\]

特殊行 \(d=0\) 的最后一层从 \(q\) 变成 \(2q\)，故该行有

\[
q^2+4q
\]

个轨道。\(\mathbf P^1(\mathbf F_q)\) 中有一个特殊行和 \(q\) 个普通行，
所以 rank-one 总轨道数为

\[
\boxed{
q(q^2+3q)+(q^2+4q)
=q^3+4q^2+4q
=q(q+2)^2.
}
\]

当 \(q=3\) 时得到 \(75\)。

验证器完全枚举 \(\mathbf F_3^8\) 的 6561 个 tensor 和有效
\(\operatorname{GL}_2(\mathbf F_3)\) 的 48 个元素，得到

\[
\#\mathcal O_{\operatorname{rank}W=0,1,2}
=(6,75,81),
\qquad
6+75+81=162.
\]

四个行方向的 rank-one 轨道数为

\[
18,\ 18,\ 18,\ 21,
\]

最后一个正是 \([1:-1]\)。验证器还逐一检查 1944 个局部点群组合、
162 个 chart-overlap tensor 恒等式与全部轨道分离键。

运行：

    python -B .\CodexAIGC.verify_char3_rank1.py --check-only

## 6. 结论边界

一般域定理由显示正规化证明；机器证书是完整 \(\mathbf F_3\) 回归，
不是形式化该一般域证明。本文没有声称：

1. 特征三 rank-zero divided-cubic 在任意非完美域上的完整分类；
2. rank-one 商栈的全局 derived enhancement；
3. 整个 weighted coproduct monoid 的 cancellation。

不过，coproduct 判据已经说明所有 rank-one 零块对象均不可分解。
