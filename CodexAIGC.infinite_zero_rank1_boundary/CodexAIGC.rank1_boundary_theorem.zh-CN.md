# 零乘法块秩一边界的完整分类（特征不为三）

## 0. 范围与结论

设 \(k\) 为任意域，且 \(\operatorname{char}(k)\ne 3\)。
在 **(1,1,2)** 型零乘法块中，固定一个秩一行方向以后，本文件完整
分类退化并集

\[
\{E=0\}\ \sqcup\ \{E\ne0,\ K=0\}.
\]

“完整”包含每个 \(P(k)\)-轨道的正规形与参数、有效群的群概形
稳定子、非代数闭域上逐点轨道与粗商的差别、两个行方向图之间的
粘合，以及各局部闭子层的闭包关系。本文件只处理
\(\operatorname{rank}(W)=1\)；\(\operatorname{rank}(W)=0\)
的 binary cubic 边界与特征三仍不在本定理范围内。

### 结果评级

| 结果 | 重要性 | 与总目标相关度 | 状态 |
|---|---:|---:|---|
| \(\operatorname{char}\ne3\) 的秩一退化并集逐点分类 | A | A | 已证明 |
| 特征二 Artin–Schreier 分裂与非约化稳定子 | A | A | 已证明、完全穷举复核 |
| 两图线丛粘合与分层粗商 | A- | A | 已证明 |
| 分层闭包及特征二饱和修正 | A | A | 已证明、有限域复核 |
| 整个秩一层（连同既有 \(EK\ne0\) 开集） | A | A | \(\operatorname{char}\ne3\) 下已完成 |

## 1. 定义与固定行方向

### 1.1 有效群

既有零块分解把原作用
\(\operatorname{GL}(V)\times\mathbb G_m\) 化成有效群

\[
H=\operatorname{GL}_2,\qquad
\rho(h)\tau=(\det h)^{-1}h^{\otimes3}\tau.
\]

原群到 \(H\) 的满同态为

\[
(g,s)\longmapsto h=s\det(g)\,g,
\]

其无效核是

\[
\{(\lambda I,\lambda^{-3}):\lambda\in k^\times\}.
\]

因此下文的稳定子均指**有效群稳定子**；原群稳定子是其在上述满同态
下的原像，并额外含有这条中心无效核。

### 1.2 秩一行方向与抛物稳定子

秩一收缩矩阵唯一写成

\[
W=u\otimes r,\qquad 0\ne u\in V\otimes\det V,\quad
0\ne r\in M^*.
\]

行方向 \([r]\in\mathbb P(M^*)\simeq\mathbb P^1\) 在 \(H\)-作用下
不变。在标准图 \(r=(1,t)\) 中把左因子规范为 \(u=e_0\)，于是
\(W=e_0(1,t)\)。保持这个 \(W\) 的有效稳定子是

\[
P=\left\{
h(a,b)=
\begin{pmatrix}1&a\\0&b\end{pmatrix}:
a\in k,\ b\in k^\times
\right\}.
\]

把 binary cubic 对称张量坐标写成

\[
f=Ae_0^3+B\,\operatorname{sym}(e_0^2e_1)
 +C\,\operatorname{sym}(e_0e_1^2)+Ee_1^3.
\]

这里 \(B,C\) 未吸收二项式系数。作用公式是

\[
\boxed{
\begin{aligned}
A'&=b^{-1}(A+3aB+3a^2C+a^3E),\\
B'&=B+2aC+a^2E,\\
C'&=b(C+aE),\\
E'&=b^2E.
\end{aligned}}
\tag{1.1}
\]

以下分类完全从 (1.1) 推出。

## 2. \(E\ne0\)：统一二维粗商

在 \(E\ne0\) 上定义

\[
q=\frac CE,\qquad
I=B-\frac{C^2}{E},\qquad
K=A-\frac{3BC}{E}+\frac{2C^3}{E^2},\qquad
J=K^2E.
\]

坐标变换
\((A,B,C,E)\leftrightarrow(q,I,K,E)\) 是正则同构；逆变换为

\[
C=qE,\qquad B=I+q^2E,\qquad A=K+3Iq+q^3E.
\]

由 (1.1) 直接得到

\[
\boxed{
q'=\frac{q+a}{b},\qquad
I'=I,\qquad K'=\frac Kb,\qquad E'=b^2E,\qquad J'=J.
}
\tag{2.1}
\]

先取 \(a=-q\) 唯一消去 \(q\)。剩余 \(\mathbb G_m\) 对
\((K,E)\) 的权分别为 \((-1,2)\)，故

\[
k[I,K,E,E^{-1}]^{P}=k[I,K^2E]=k[I,J].
\]

### 定理 2.1

映射 \((A,B,C,E)\mapsto(I,J)\) 给出仿射范畴商

\[
\{E\ne0\}/\!/P\simeq\mathbb A^2_{I,J}.
\]

在任意代数闭扩域上，每个几何纤维的底层约化点集恰为一个轨道。
需要保留一个 scheme-theoretic 限定：在 \(J=0\) 上，逆像由
\(K^2=0\) 定义，因而是 \(K=0\) 轨道的非约化加厚；所以这里的
“几何轨道商”只指约化纤维的点集，而不是最强的逐 scheme 纤维陈述。
其两个互斥子层如下。

#### (a) \(K\ne0\)

取 \(a=-C/E,\ b=K\)，得到唯一正规形

\[
\boxed{(A,B,C,E)=(1,I,0,J),\qquad J\ne0.}
\]

稳定子平凡。这个既有稠密开层由
\((I,J)\in k\times k^\times\) 完整分类，逐点轨道与粗商没有差别。

#### (b) \(K=0\)

先取 \(a=-C/E\)，得到 \((0,I,0,E)\)，其中 \(E\ne0\)。
两个这样的正规形在 \(P(k)\) 下同轨，当且仅当

\[
I=I',\qquad E'/E\in(k^\times)^2.
\]

所以 \(k\)-点轨道的完备参数是

\[
\boxed{(I,[E])\in k\times k^\times/(k^\times)^2.}
\tag{2.2}
\]

若为每个平方类选代表 \(\varepsilon\)，正规形可写成
\(\boxed{(0,I,0,\varepsilon)}\)。有效群稳定子概形为

\[
\boxed{\mu_2=\{a=0,\ b^2=1\}.}
\]

在奇特征中其几何点为 \(\{\pm1\}\)；在特征二中 \(\mu_2\) 是非约化
群概形，而对任意特征二的域仅有一个 \(k\)-点。

这个子层的粗商只保留 \(I\)：

\[
\{E\ne0,K=0\}/\!/P\simeq\mathbb A^1_I.
\]

平方类正是
\(H^1_{\mathrm{fppf}}(k,\mu_2)=k^\times/(k^\times)^2\)
记录的有理轨道分裂；商栈在本层的惯性为 \(\mu_2\)。

### 2.2 与既有开层的粘合

在粗商 \(\mathbb A^2_{I,J}\) 中，\(K=0\) 约化子层的像正好是
Cartier 除子 \(J=0\)；其 scheme-theoretic 逆像则带有上述
\(K^2=0\) 加厚。于是 \(K\ne0\) 的 \((I,J)\) 分类与本文件的
\(K=0\) 分类在粗商层面无缝粘合；但在 \(J=0\) 上，粗商忘掉
平方类并出现 \(\mu_2\) 惯性。这正是粗商、scheme 纤维与逐点
轨道集不能混同的地方。

## 3. \(E=0\)、特征不为二

本节假设 \(\operatorname{char}(k)\ne2,3\)。作用化成

\[
A'=b^{-1}(A+3aB+3a^2C),\qquad
B'=B+2aC,\qquad C'=bC.
\]

### 3.1 \(C\ne0\)

定义

\[
H=AC-\frac34B^2.
\]

取 \(a=-B/(2C),\ b=C^{-1}\)，便得到唯一正规形

\[
\boxed{(A,B,C,E)=(H,0,1,0),\qquad H\in k.}
\tag{3.1}
\]

因此 \(H\) 完整分类 \(P(k)\)-轨道，稳定子平凡，作用是显式
\(P\)-torsor，且几何商与逐点商均为 \(\mathbb A^1_H\)。
令 \(q=B/(2C)\)，则

\[
q'=(q+a)/b,\qquad C'=bC,\qquad H'=H,
\]

所以不变量环正是 \(k[H]\)。

### 3.2 \(C=0,\ B\ne0\)

此时 \(B'=B\)。取 \(a=-A/(3B)\)，得到唯一正规形

\[
\boxed{(0,B,0,0),\qquad B\in k^\times.}
\tag{3.2}
\]

参数 \(B\) 完整分类逐点及几何轨道。稳定子为

\[
\boxed{\mathbb G_m=\{a=0,\ b\in\mathbb G_m\}.}
\]

粗商为 \(\mathbb G_{m,B}\)，商栈为
\(\mathbb G_{m,B}\times B\mathbb G_m\)。

### 3.3 \(C=B=0\)

若 \(A\ne0\)，取 \(b=A\)，唯一正规形为

\[
\boxed{(1,0,0,0),}
\tag{3.3}
\]

稳定子为

\[
\boxed{\mathbb G_a=\{b=1,\ a\in\mathbb G_a\}.}
\]

若 \(A=0\)，正规形是零张量
\(\boxed{(0,0,0,0)}\)，稳定子为整个 \(P\)。
这两个子层各自的粗商都是一点，但它们不能在并集上被仿射范畴商
分开：非零 \(A\)-轨道的闭包包含零轨道。

### 3.4 奇特征互斥表

| 子层 | \(k\)-点正规形 | 参数 | 有效稳定子 | 粗几何商 |
|---|---|---|---|---|
| \(E\ne0,K=0\) | \((0,I,0,\varepsilon)\) | \(I,[E]\) | \(\mu_2\) | \(\mathbb A^1_I\) |
| \(E=0,C\ne0\) | \((H,0,1,0)\) | \(H\in k\) | \(1\) | \(\mathbb A^1_H\) |
| \(E=C=0,B\ne0\) | \((0,B,0,0)\) | \(B\in k^\times\) | \(\mathbb G_m\) | \(\mathbb G_m\) |
| \(E=C=B=0,A\ne0\) | \((1,0,0,0)\) | 无 | \(\mathbb G_a\) | 点 |
| \(A=B=C=E=0\) | \((0,0,0,0)\) | 无 | \(P\) | 点 |

## 4. \(E=0\)、特征二

现在设 \(\operatorname{char}(k)=2\)。binary-cubic 分解仍有效；
但 \(2aC=0\) 使上一节的平移切片失效。公式变成

\[
A'=b^{-1}(A+aB+a^2C),\qquad B'=B,\qquad C'=bC.
\tag{4.1}
\]

### 4.1 \(C\ne0\)：Artin–Schreier 型分类

定义

\[
D=AC,\qquad \wp_B(u)=u^2+Bu.
\]

由 (4.1) 得

\[
B'=B,\qquad C'=bC,\qquad
D'=D+(aC)B+(aC)^2.
\tag{4.2}
\]

先令 \(b=C^{-1}\) 把 \(C\) 规范为 \(1\)。于是 \(P(k)\)-轨道的
完备参数是

\[
\boxed{
\left(B,\ [D]\right),\qquad
B\in k,\quad [D]\in k/\wp_B(k).
}
\tag{4.3}
\]

若为每个加法陪集选择代表 \(\delta\)，正规形为
\(\boxed{(\delta,B,1,0)}\)。其有效稳定子概形是有限平坦二阶群概形

\[
\boxed{
\mathcal K_B=\ker(\wp_B)
=\operatorname{Spec}k[u]/(u^2+Bu).
}
\tag{4.4}
\]

它有两个几何型：

- \(B\ne0\) 时，\(\mathcal K_B\simeq\underline{\mathbb Z/2}\)
  为 étale 常群概形；有两个 \(k\)-点 \(u=0,B\)；
- \(B=0\) 时，\(\mathcal K_0=\alpha_2\) 非约化；域上仅有单位
  \(k\)-点。

特别地，\(B\ne0\) 时先把 \(D\) 除以 \(B^2\)，得到

\[
k/\wp_B(k)\simeq k/\{v^2+v:v\in k\};
\]

而 \(B=0\) 时

\[
k/\wp_0(k)=k/k^2.
\]

若 \(k\) 非完美，后一商通常非零，不能误删。

尽管逐点轨道有 (4.3) 的额外陪集，仿射范畴商只保留 \(B\)：

\[
\boxed{
\{E=0,C\ne0\}/\!/P\simeq\mathbb A^1_B.
}
\tag{4.5}
\]

证明是：在 \(C\) 可逆后，加法多项式
\(u\mapsto u^2+Bu\) 是有限平坦满态射，故几何上沿 \(D\) 传递；
再除去 \(C\) 的 \(\mathbb G_m\)-缩放。不变量环为 \(k[B]\)。
粗商的几何纤维是单轨道，但一个 \(k\)-纤维可按 (4.3) 分裂成多个
\(P(k)\)-轨道。

### 4.2 \(C=0\)

此时 \(A'=b^{-1}(A+aB),\ B'=B\)，所以第 3.2–3.3 节的正规形与
稳定子原样成立：

| 子层 | 正规形 | 参数 | 有效稳定子 |
|---|---|---|---|
| \(E=C=0,B\ne0\) | \((0,B,0,0)\) | \(B\in k^\times\) | \(\mathbb G_m\) |
| \(E=C=B=0,A\ne0\) | \((1,0,0,0)\) | 无 | \(\mathbb G_a\) |
| 零张量 | \((0,0,0,0)\) | 无 | \(P\) |

### 4.3 特征二互斥表

为了显示稳定子跃迁，应把 \(C\ne0\) 再按 \(B\) 分成两层。

| 子层 | \(k\)-点正规形 | 参数 | 有效稳定子 | 粗几何商 |
|---|---|---|---|---|
| \(E\ne0,K=0\) | \((0,I,0,\varepsilon)\) | \(I,[E]\) | 非约化 \(\mu_2\) | \(\mathbb A^1_I\) |
| \(E=0,C\ne0,B\ne0\) | \((\delta,B,1,0)\) | \(B,[\delta]\in k/\wp_B(k)\) | \(\mathbb Z/2\) | \(\mathbb G_{m,B}\) |
| \(E=0,C\ne0,B=0\) | \((\delta,0,1,0)\) | \([\delta]\in k/k^2\) | \(\alpha_2\) | 点 |
| \(E=C=0,B\ne0\) | \((0,B,0,0)\) | \(B\in k^\times\) | \(\mathbb G_m\) | \(\mathbb G_m\) |
| \(E=C=B=0,A\ne0\) | \((1,0,0,0)\) | 无 | \(\mathbb G_a\) | 点 |
| 零张量 | \((0,0,0,0)\) | 无 | \(P\) | 点 |

## 5. 两个行方向图的粘合

在第一图写 \(r=(1,t)\)，在第二图写 \(r=(s,1)\)，重叠处
\(s=t^{-1}\)。既有 lift

\[
h=\operatorname{diag}(t^{-1},1)
\]

给出四个原始坐标的过渡

\[
\boxed{
A_1=t^{-2}A_0,\qquad
B_1=t^{-1}B_0,\qquad
C_1=C_0,\qquad
E_1=tE_0.
}
\tag{5.1}
\]

由此得到

\[
\boxed{
\begin{aligned}
I_1&=t^{-1}I_0,&
K_1&=t^{-2}K_0,&
J_1&=t^{-3}J_0,\\
H_1&=t^{-2}H_0,&
B_1&=t^{-1}B_0,&
D_1&=t^{-2}D_0.
\end{aligned}}
\tag{5.2}
\]

特征二的陪集粘合也严格相容：令 \(u_1=t^{-1}u_0\)，则

\[
\wp_{B_1}(u_1)=t^{-2}\wp_{B_0}(u_0),
\qquad [D_1]=t^{-2}[D_0].
\tag{5.3}
\]

平方类数据按

\[
[E_1]=[tE_0]
\tag{5.4}
\]

变换，因此不是未经扭转的固定平方类因子。

为避免线丛号数约定歧义，本文件规定：
\(\mathcal O(n)\) 的局部纤维坐标满足
\(v_1=t^{-n}v_0\)。于是分层粗商在整个行方向
\(\mathbb P^1\) 上粘成：

| 子层 | 全局粗商 |
|---|---|
| 全部 \(E\ne0\) | \(\operatorname{Tot}(\mathcal O(1)\oplus\mathcal O(3))\)，坐标 \((I,J)\) |
| \(E\ne0,K=0\) | \(\operatorname{Tot}(\mathcal O(1))\)，即 \(J=0\) |
| \(E=0,C\ne0,\ \operatorname{char}\ne2\) | \(\operatorname{Tot}(\mathcal O(2))\)，坐标 \(H\) |
| \(E=0,C\ne0,\ \operatorname{char}=2\) | \(\operatorname{Tot}(\mathcal O(1))\)，坐标 \(B\) |
| \(E=C=0,B\ne0\) | \(\operatorname{Tot}(\mathcal O(1))^\times\) |
| \(E=C=B=0,A\ne0\) | \(\mathbb P^1\) |
| 零张量 | \(\mathbb P^1\) |

这些是**分层粗商**。平方类与 Artin–Schreier 陪集属于相应商栈的
有理点扭转数据，不能从表中的粗商 \(k\)-点恢复。

## 6. 闭包与邻接

### 6.1 \(K=0\) 层的特征二饱和修正

在 \(E\ne0\) 上，

\[
K=0
\iff
R:=AE^2-3BCE+2C^3=0.
\tag{6.1}
\]

求闭包必须把理想对 \(E\) 饱和，不能只把 \(E=0\) 代入一个可能
含 \(E\) 因子的方程。

- 若 \(\operatorname{char}(k)\ne2,3\)，则
  \((R):E^\infty=(R)\)，所以闭包是 \(V(R)\)，其 \(E=0\)
  边界满足 \(C=0\)。
- 若 \(\operatorname{char}(k)=2\)，则

  \[
  R=E(AE+BC).
  \]

  因而真正的闭包是

  \[
  \boxed{V(AE+BC),}
  \tag{6.2}
  \]

  其 \(E=0\) 边界满足 \(BC=0\)。直接使用 \(V(R)\) 会错误地
  添入整个 \(E=0\) 分量。

### 6.2 局部闭子层的集合闭包

记 \(\mathcal S_K=\{E\ne0,K=0\}\)，并在 \(E=0\) 中记

\[
\begin{aligned}
\mathcal S_C&=\{C\ne0\},\\
\mathcal S_B&=\{C=0,B\ne0\},\\
\mathcal S_A&=\{C=B=0,A\ne0\},\\
\mathcal S_0&=\{A=B=C=0\}.
\end{aligned}
\]

则奇特征下：

\[
\begin{aligned}
\overline{\mathcal S_K}
 &=\mathcal S_K\cup\mathcal S_B\cup\mathcal S_A\cup\mathcal S_0,\\
\overline{\mathcal S_C}
 &=\{E=0\},\\
\overline{\mathcal S_B}
 &=\mathcal S_B\cup\mathcal S_A\cup\mathcal S_0,\\
\overline{\mathcal S_A}
 &=\mathcal S_A\cup\mathcal S_0.
\end{aligned}
\tag{6.3}
\]

特征二中把
\(\mathcal S_C\) 分成
\(\mathcal S_{C,\ne0}=\{C\ne0,B\ne0\}\) 与
\(\mathcal S_{C,0}=\{C\ne0,B=0\}\)。此时

\[
\begin{aligned}
\overline{\mathcal S_K}
 &=\mathcal S_K\cup\mathcal S_{C,0}
   \cup\mathcal S_B\cup\mathcal S_A\cup\mathcal S_0,\\
\overline{\mathcal S_{C,\ne0}}&=\{E=0\},\\
\overline{\mathcal S_{C,0}}
 &=\mathcal S_{C,0}\cup\mathcal S_A\cup\mathcal S_0,\\
\overline{\mathcal S_B}
 &=\mathcal S_B\cup\mathcal S_A\cup\mathcal S_0,\\
\overline{\mathcal S_A}
 &=\mathcal S_A\cup\mathcal S_0.
\end{aligned}
\tag{6.4}
\]

这些闭包均在固定行图的四维 \(f\)-空间中取；过渡 (5.1) 保持
这些条件，因此它们全局粘合。

### 6.3 单个几何轨道的闭包

奇特征、\(E=0,C\ne0\) 中，参数为 \(H\) 的轨道闭包是不可约二次
曲面

\[
E=0,\qquad AC-\frac34B^2=H.
\tag{6.5}
\]

- \(H\ne0\) 时，\(C=0\) 边界由 \(B^2=-4H/3\) 给出；在代数闭包
  上有两个 \(\mathcal S_B\)-轨道。
- \(H=0\) 时，边界为 \(B=0\)，包含 \(\mathcal S_A\) 与零轨道。

特征二、\(E=0,C\ne0\) 中，固定 \(B\) 的**几何**轨道闭包是

\[
E=0,\qquad B=B_0,
\tag{6.6}
\]

即整个 \((A,C)\)-平面；不同的 Artin–Schreier \(k\)-点轨道在代数
闭包后成为同一几何轨道。若 \(B_0\ne0\)，边界是相应
\(\mathcal S_B\)-轨道；若 \(B_0=0\)，边界分成
\(\mathcal S_A\) 与零轨道。

在任意允许特征中，\(\mathcal S_B\) 的每个固定 \(B\ne0\) 轨道是
闭的仿射直线；\(\mathcal S_A\) 的非零轨道闭包额外含有零点。

这些非闭轨道说明：整个退化并集不存在一个同时把每个轨道作为纤维
并又保持仿射范畴商性质的分离粗空间。正确的全局对象是分层商栈
\([\mathcal D/P]\)；若只需可计算参数，应使用上表的局部闭分层粗商。

## 7. 有限域完整核验

标准库程序对固定行方向的全部四元组完成了：

- \(\mathbb F_2\) 的 \(2^4=16\) 个 \(f\)；
- \(\mathbb F_5\) 的 \(5^4=625\) 个 \(f\)；
- 每个 \(P(k)\)-轨道逐元素生成；
- 分类键的纤维与轨道逐元素比较；
- 每个轨道的正规形与 \(k\)-点稳定子阶逐一比较。

| 域 | 全部 \(P(k)\)-轨道 | \(EK\ne0\) | 退化并集 | 退化分层 |
|---|---:|---:|---:|---|
| \(\mathbb F_2\) | 10 | 2 | 8 | \(K0:2,\ C\text{-char2}:3,\ B:1,\ A:1,\ zero:1\) |
| \(\mathbb F_5\) | 41 | 20 | 21 | \(K0:10,\ C\text{-odd}:5,\ B:4,\ A:1,\ zero:1\) |

对 \(\mathbb F_2\)，每个行方向恰有 \(10\) 个轨道，而
\(\mathbb P^1(\mathbb F_2)\) 有 \(3\) 个方向，故秩一层共有
\(3\cdot10=30\) 个轨道，与冻结的完整零块枚举完全吻合。

程序另在 \(\mathbb F_2,\mathbb F_5,\mathbb F_7,\mathbb F_{11}\)
各执行 1200 组确定性随机回归，核对 \(P\) 作用律、全部不变量与
正规化、两图过渡、相对不变量 \(R'=b^3R\)、特征二饱和方程
\(S=AE+BC\) 的变换律 \(S'=bS\)，以及 Artin–Schreier 陪集过渡。
另有 300 组 **Fraction** 精确有理数检查，不依赖浮点数。

## 8. 复现与证书

在本目录运行：

    python .\CodexAIGC.verify_rank1_boundary.py
    python .\CodexAIGC.verify_rank1_boundary.py --check-only

两条命令都会重算全部数学证书；第二条还检查 manifest 中三个冻结
文件的 SHA256 与字节数。程序仅使用 Python 标准库。

## 9. 结论边界

结合既有 \(EK\ne0\) 正规形，本文件完成了
\(\operatorname{char}(k)\ne3\) 时零乘法块整个
\(\operatorname{rank}(W)=1\) 层：

- 行方向给出 \(\mathbb P^1\)；
- 每个行方向上的 \(P\)-轨道由第 2–4 节穷尽；
- 两图按第 5 节粘合；
- 非代数闭域的平方类与 Artin–Schreier 类被保留；
- 粗商、几何轨道与 \(k\)-点轨道严格区分。

仍未完成的是 \(\operatorname{rank}(W)=0\) 的所有域统一
binary-cubic 表，以及特征三的秩一替代分解。
