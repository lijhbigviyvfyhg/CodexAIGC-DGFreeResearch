# arXiv:1711.01156v1：二次 Veronese 修正与下游边界

## 1. 审计对象与结论

对象是 Mao–Gao–Yang–Chen 的
[DG polynomial algebras and their homological properties](https://arxiv.org/abs/1711.01156v1)
中非平凡正规形

\[
A=k[x_1,\ldots,x_n],\qquad |x_i|=1,\qquad d(x_i)=x_1x_i.
\]

本文档独立复核其 Proposition 5.1 及向 Theorem 5.2、Corollary 6.3
传播的结论。核心修正为

\[
\boxed{
H(A)\cong k[x_2,\ldots,x_n]^{(2)}
=\bigoplus_{q\ge0}k[x_2,\ldots,x_n]_{2q}.
}
\]

右端是二次 Veronese 子环。除 \(n\le2\) 的低维情形外，它不是由
所有二次单项式自由生成的多项式环。

| 结论 | 重要性 | 相关度 | 状态 |
|---|---:|---:|---|
| 正确上同调是二次 Veronese | 5/5 | 5/5 | 已证明、矩阵复核 |
| Proposition 5.1 在 \(n\ge3\) 的 polynomial 断言错误 | 5/5 | 5/5 | 显式关系反例 |
| 非平凡 \(n\ge3\) 不 homologically smooth | 5/5 | 5/5 | 由奇异锥顶与 formality |
| Gorenstein 的正确奇偶边界 | 4/5 | 4/5 | canonical module 与 h-vector 复核 |
| Theorems 6.2/6.4 的一般 chain map | 4/5 | 4/5 | 本包未形式化 |

## 2. 上同调的直接计算

设 \(f=x_{i_1}\cdots x_{i_q}\) 是总次数 \(q\) 的单项式。分次
Leibniz 规则与底层普通交换乘法给出

\[
\begin{aligned}
d(f)
&=\sum_{j=1}^q(-1)^{j-1}
x_{i_1}\cdots d(x_{i_j})\cdots x_{i_q}\\
&=\left(\sum_{j=1}^q(-1)^{j-1}\right)x_1f\\
&=\begin{cases}
x_1f,&q\text{ 为奇数},\\
0,&q\text{ 为偶数}.
\end{cases}
\end{aligned}
\]

该公式在特征二中也成立，因为交替和退化成 \(q\bmod2\)。

多项式环中 \(x_1\) 不是零因子，所以奇次微分是单射。于是

\[
H^{2q+1}(A)=0,
\qquad
H^{2q}(A)
=A^{2q}/x_1A^{2q-1}
\cong k[x_2,\ldots,x_n]_{2q}.
\]

这些同构保持乘法，故得到二次 Veronese 环，而不只是同维向量空间。

## 3. 最小反例与维数证书

取 \(n=3\)，令

\[
a=[x_2^2],\qquad b=[x_2x_3],\qquad c=[x_3^2].
\]

则

\[
\boxed{ac=b^2},
\qquad
H(A)\cong k[a,b,c]/(ac-b^2).
\]

这已经否定“三个二次类代数独立”。更一般地，令
\(m=n-1\)，二次单项式数为

\[
N=\binom{m+1}{2}.
\]

若它们自由生成，则二次生成次数上的维数应为
\(\binom{N+1}{2}\)；实际 Veronese 维数为
\(\binom{m+3}{4}\)。二者在 \(m\ge2\) 时之差严格为正，即存在
二次关系。

独立脚本对素域 \(\mathbb F_2,\mathbb F_3,\mathbb F_5\)、生成元数
\(1\le n\le6\)、cohomological degree \(0\le d\le10\) 明确构造
所有单项式基和微分矩阵，共完成 \(198\) 个上同调维数比较；每一项
都等于 Veronese 公式。

## 4. Formality、smoothness 与 Gorenstein 修正

### Formality 保留

令 \(S=k[x_2,\ldots,x_n]\)。偶次子环
\(S^{(2)}\subset A\) 由 cocycles 组成，包含映射

\[
S^{(2)}\hookrightarrow A
\]

在上同调上就是上一节的同构。因此非平凡正规形仍然 formal。
原文 Theorem 5.2 的 formality 部分不依赖错误的自由性。

### Smoothness 在高秩失败

把 \(S^{(2)}\) 按 Veronese 次数重分次后，其锥顶的 Krull 维数是
\(m\)，而 embedding dimension 是

\[
\binom{m+1}{2}.
\]

当 \(m\ge2\) 时后者严格大于前者，故锥顶奇异。对有限型交换代数，
这排除 homological smoothness；再用 DG 代数 homological
smoothness 的拟同构不变性，得到

\[
\boxed{\text{非平凡 }n\ge3\text{ 时 }A\text{ 不 homologically smooth}.}
\]

因此这些对象不可能是 Calabi–Yau DG 代数。

### Gorenstein 的正确边界

对 \(m\ge2\)，二次 Veronese 的 canonical module 为

\[
\omega_{S^{(2)}}=\bigoplus_q S_{2q-m}.
\]

它恰在 \(m\) 为偶数时是环本身的一个 rank-one grading shift。
再加入 \(m=0,1\) 的低维例外，非平凡正规形的 Gorenstein 范围是

\[
\boxed{n=1,\quad n=2,\quad\text{或 }n\text{ 为奇数}.}
\]

等价地，所有偶数 \(n\ge4\) 都给出原“全部 Gorenstein”断言的
反例。脚本独立计算 \(1\le m\le7\) 的 Hilbert numerator；
其 h-vector 恰在 \(m=1\) 或 \(m\) 偶时对称，与 canonical-module
判据吻合。

## 5. 对论文定理链的影响

- Theorems 3.1、4.1 与 Corollaries 4.2、4.3 是微分/同构分类，
  不依赖 Proposition 5.1 的自由性，全文审计中复算通过。
- Proposition 5.1 的偶奇向量空间计算可保留，但其 polynomial
  结论在 \(n\ge3\) 错。
- Theorem 5.2 的 formality 保留；非平凡 \(n\ge3\) 的 smoothness
  失败；Gorenstein 需按上一节限制。
- Theorem 6.2 是“上同调真为 degree-two polynomial algebra”时的
  强条件命题。本包未否定该条件定理，但非平凡 \(n\ge3\) 不满足其
  假设。
- Corollary 6.3 把错误的 Proposition 5.1 代入 Theorem 6.2；
  对 \(n\ge3\) 其 Calabi–Yau 结论错误，因为对象已经不 smooth。
- Theorem 6.4 与零微分 Corollary 6.5 走另一条 degree-one
  polynomial 路径；rank-one 结论已由独立 \(RHom\) 计算支持。

## 6. 与 arXiv:1805.02001v1 的关系

[Isomorphism problem and homological properties of DG free algebras](https://arxiv.org/abs/1805.02001v1)
明确以 [MGYC] 引用 1711.01156v1。两篇论文在 rank one 时研究的
零微分底层代数相同，因为

\[
k\langle x\rangle=k[x].
\]

1711.01156v1 的 Corollary 6.5 给出 rank-one \(0\)-CY；1805.02001v1
的 Proposition 6.2/Remark 6.3 却给出相反断言。根项目中的独立
\(A^e\)-resolution 与 \(RHom\) 计算支持前者的 rank-one 结论。

另一方面，1711.01156v1 自己的非平凡高秩 CY 结论受 Veronese 错误
影响，所以不能把该论文当作 1805.02001v1 高秩同调结论的无条件
外部担保。

## 7. 复现与边界

运行

\[
\texttt{python CodexAIGC.verify\_veronese\_cohomology.py --check-only}.
\]

证书覆盖有限次数矩阵、自由多项式维数差、锥顶 embedding dimension
和 h-vector。一般 Veronese 等式、canonical module 公式及
homological smoothness 的拟同构不变性由正文数学证明使用，不被
有限次数测试替代。

本包没有形式化 Theorems 6.2、6.4 的一般 bimodule chain map，也
没有审计 journal 后续版本是否修订 v1。完整 20/20 页逐页审计与
公式页视觉核验保存在相邻的
[literature_work](../CodexAIGC.literature_work/) 包中。
