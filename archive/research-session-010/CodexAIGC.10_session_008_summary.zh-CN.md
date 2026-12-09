# Session 008：一般三层权重与 \(m=2\) 边界闭合

日期：2026-08-26

本 session 集成两个已经冻结并通过独立终审的结果包：

- CodexAIGC.weighted_three_layer_nm/，manifest SHA256
  f5dfd07b74c6811896c854ad8061b48a7b0153983a4911e84751b4dd46540ba3；
- CodexAIGC.m2_three_layer_boundary/，manifest SHA256
  ba6ba13794515c948b104af1d447a57207b633f8afc65e23efc0a42117f7d6a2。

两个包均保持冻结；本 session 只更新根级索引、定理汇编、结果台账和
SQLite 数据库。

## 1. R048：\(m\ge3\) 的任意固定 \(n\) 三层定理

固定任意域 \(k\)、\(m\ge3\)、\(n\ge2\)，考虑 generator support 包含于

\[
\{m,nm-1,nm\}
\]

的 connected cochain tensor DG algebras。记三层生成空间为

\[
X=V_m,\qquad Z=V_{nm-1},\qquad Y=V_{nm}.
\]

权重算术强制

\[
dX=dY=0,\qquad dZ=L+q,
\]

其中

\[
L:Z\to Y,\qquad q:Z\to X^{\otimes n}.
\]

完整 graded triangular automorphism 为

\[
X\mapsto PX,\qquad
Z\mapsto QZ,\qquad
Y\mapsto RY+H(Y),
\]

并且

\[
L'=RLQ^{-1},\qquad
q'=P^{\otimes n}qQ^{-1}+HLQ^{-1}.
\]

因此完整严格同构不变量为

\[
\boxed{
[(X,\ker L,q|_{\ker L})],\quad
\operatorname{rank}L,\quad
\dim\operatorname{coker}L.
}
\]

若 \(r=\operatorname{rank}L\)、\(c=\dim\operatorname{coker}L\)，则

\[
\boxed{
A\cong
M(X,\ker L,q|_{\ker L})
*_kD_{nm-1}^{\,r}
*_kS_{nm}^{\,c}.
}
\]

reduced support \(\{m,nm-1\}\) 是 generator-separated；结合有限
colored multioperator 的 centroid/Fitting--Krull--Schmidt 核心，得到
不可分解因子多重集唯一。indecomposable quotient 的可加性又说明：即使
factor 先在全部有限正权 tensor DG algebras 中寻找，也会自动回到原 family。

结论的量词是：对每个固定 \((m,n)\)，若

\[
A,B,C\in\mathfrak F_{m,n},
\qquad A*_kC\cong B*_kC,
\]

则 \(A\cong B\)。这里 ambient 只扩大 factor search 的范围，不允许把
family 外任意公共因子当作可消去因子，也不把不同的 \(n\) 混入同一陈述。

### 有限精确回归

在 \(\mathbf F_2\)、\((m,n)=(3,3)\)、support \(\{3,8,9\}\) 的窗口中：

| 项目 | 数值 |
|---|---:|
| profiles | 22 |
| raw square-zero differentials | 66,374 |
| strict orbits | 2,074 |
| atomic / decomposable | 1,938 / 136 |
| block-decomposition evaluations | 179 |
| stabilization fibers | 350 |
| atom-multiset ambiguities | 0 |
| cancellation collisions | 0 |

primary 与独立 literal ordered-word 实现逐项一致。该计算只回归有限坐标
实现；任意域定理由权重、三角消元和 Krull--Schmidt 证明。

评级：重要性 \(5/5\)，相关性 \(4/5\)，证明置信等级 A。

## 2. R049：\(m=2\) 的完整边界

固定一个 \(n\ge2\)，support 为

\[
\{2,2n-1,2n\}.
\]

旧的 R048 normal form 在此失败，因为 weight \(2n+1\) 中真实出现
\(X\otimes Z\) 与 \(Z\otimes X\)。正确的参数是

\[
dX=C,\qquad dZ=L+Q,\qquad dY=A+B,
\]

其中

\[
C:X\to Z,\quad
L:Z\to Y,\quad
Q:Z\to X^{\otimes n},\quad
A:Y\to X\otimes Z,\quad
B:Y\to Z\otimes X.
\]

\(C\) 只可能在 \(n=2\) 非零。冻结定理保留了任意特征下的全部
\(d^2\) 方程和完整 triangular action；特别是 \(n=2\) 的
\(Z\otimes Z\) 方程保留真正的负号，且 triangular \(H\) 会同时改变
\(Q,A,B\)。

线性部分

\[
X\xrightarrow C Z\xrightarrow L Y
\]

的同调给出

\[
H_2=\ker C,\qquad
H_3=\ker L/\operatorname{im}C,\qquad
H_4=\operatorname{coker}L.
\]

非线性参数内在下降为

\[
q:H_3\to H_2^{\otimes n},\qquad
a:H_4\to H_2\otimes H_3,\qquad
b:H_4\to H_3\otimes H_2,
\]

满足唯一 residual relation

\[
\boxed{
(\operatorname{id}_{H_2}\otimes q)a
+(q\otimes\operatorname{id}_{H_2})b=0.
}
\]

令 \(r_2=\operatorname{rank}C\)、\(r_3=\operatorname{rank}L\)，完整
normal form 为

\[
\boxed{
A\cong
D_2^{\,r_2}
*_kD_{2n-1}^{\,r_3}
*_kN_n(H_2,H_3,H_4;q,a,b).
}
\]

所以完整严格同构不变量为

\[
\boxed{
r_2,\quad r_3,\quad
[(H_2,H_3,H_4;q,a,b)].
}
\]

reduced datum 是有限三色 nonsymmetric multioperator datum。其
pure-block ideals 正好对应 DG coproduct factors；centroid/Fitting
论证给出 Krull--Schmidt。剩余 triangular stabilizer 虽然使 quotient
groupoid 比线性三色 datum groupoid 多一个幺幂核，但它在 reduced
同构类上作用平凡，不破坏因子多重集。

因此，对每个固定 \(n\)，若

\[
A,B,C\in\mathfrak B_n,\qquad
A*_kC\cong B*_kC,
\]

则 \(A\cong B\)。同样，ambient 只指 factor search；三个 cancellation
量词都在同一固定-\(n\) factor-closed family 内。

这一结果精确区分：

\[
\boxed{
\text{旧 normal form 失败}
\not\Longrightarrow
\text{cancellation 失败}.
}
\]

被旧坐标遗漏的 \(XZ/ZX\) 项在正确模型中成为 \(a,b\)，并没有逃离
Krull--Schmidt 机制。R048 的冻结定理排除 \(m=2\)；R049 现在用更大的
homology residual datum 解决该边界，而不修改 R048 的原陈述。

### \(\mathbf F_2\) 标量表

对 \(\dim X=\dim Z=\dim Y=1\)：

| 范围 | raw 参数点 | square-zero 点 | strict orbits | atomic / decomposable |
|---|---:|---:|---:|---:|
| \(n\ge3\) | 16 | 8 | 7 | 4 / 3 |
| \(n=2\) | 32 | 10 | 8 | 4 / 4 |

primary coordinate enumerator 与不 import 主程序的 literal chain-map
verifier 完全一致。

评级：重要性 \(5/5\)，相关性 \(4/5\)，证明置信等级 A。

## 3. Q002 的新边界

R048 与 R049 合并后，三层 family

\[
\{m,nm-1,nm\},\qquad m\ge2,\ n\ge2,
\]

对每个固定 \((m,n)\) 都已解决严格同构、ambient factor heredity、
Krull--Schmidt 和 cancellation。Q002 仍然开放于一般 weighted support，
尤其是更多层或其他 nonlinear triangular mixing；本 session 没有把三个量词
扩张到 family 外。

## 4. Replay

从项目根目录运行：

~~~powershell
python .\CodexAIGC.weighted_three_layer_nm\CodexAIGC.enumerate_three_layer_n3_f2.py --check-only
python .\CodexAIGC.weighted_three_layer_nm\CodexAIGC.verify_three_layer_n3_literal.py --check-only
python .\CodexAIGC.m2_three_layer_boundary\CodexAIGC.enumerate_m2_boundary.py --check-only
python .\CodexAIGC.m2_three_layer_boundary\CodexAIGC.verify_m2_boundary_literal.py --check-only
python .\CodexAIGC.init_database.py
~~~

前四条应打印 PASS；数据库初始化脚本应可重复运行而不产生语义漂移。

## 5. 本 session 的数据库记录

- 新结果：R048、R049；
- 更新问题：Q002；
- 新实验：两个 package 各自的 primary 与 independent/literal verifier，
  共四条；
- 新 session：SESSION-RESEARCH-008；
- 新依赖：weighted general framework、coproduct、generator-separated
  Krull--Schmidt、旧三层边界与 Q002 之间的九条精确关系；
- 没有新增论文，也没有修改两个冻结包。

## 6. 下一步

1. 在一般 weighted support 中寻找 Krull--Schmidt/cancellation 的下一处
   真正边界或反例；
2. 对大维数 reduced 三色 datum 做有限域 orbit、stabilizer 与 moduli
   几何；
3. 继续 Q005 的全局 quotient-stack/coarse-moduli 构造；
4. 将 arbitrary-letter Lean 结果推广到任意系数环、Koszul signs 和
   quotient tensor-algebra universal property。

## 7. 根级终审修复

独立只读终审发现一处 P2 同步遗漏：定理汇编 §12 的旧 open-question 文本
仍只列 \(\{m,2m-1,2m\}\)。最终稿已改为：标准、linearizable、
generator-separated 和所有固定 \((m,n)\) 的
\(\{m,nm-1,nm\}\)、\(m\ge2,n\ge2\) 三层 family 均已解决；只有这些
family 外的一般 weighted support 仍开放。该修复不改变 R048/R049 的数学
陈述、冻结包或四条 replay 结果。
