# minimal `(1,1,2)`：七个非零二维代数块在一般域上的轨道

## 0. 结论先行

令 \(k\) 为任意域。固定一个二维结合（不预设有幺）代数 \(B\) 后，沿用已经冻结的 minimal 分类定理：

\[
(\chi_L,\chi_R,[\tau])
\in
\operatorname{Char}(B)^2
\times
HH^3_{\mathrm{nu}}\!\left(B,{}_{\chi_L}k_{\chi_R}\right),
\]

再除以域值群

\[
H_B(k)=\operatorname{Aut}_{k\text{-alg}}(B)(k)\times k^\times_{(z)}.
\]

这里 character 是允许为零的乘法 \(k\)-线性映射 \(B\to k\)，第二个 \(\mathbb G_m\) 来自次数二生成元 \(z\) 的伸缩。本文采用作用约定

\[
(g,s)\cdot(\chi_L,\chi_R,[\tau])
=
\left(
\chi_L\circ g^{-1},
\chi_R\circ g^{-1},
\left[s\,\tau\circ(g^{-1})^{\otimes3}\right]
\right).
\]

若把实际换元写成 \(z\mapsto c z\)，则这里的 \(s\) 可以取 \(c^{-1}\)；这只改变参数名，不改变轨道。

本文的范围严格限定为：

\[
\text{strict }k\text{-rational orbit set}
\quad\text{及其在 }H_B(k)\text{ 中的稳定子群。}
\]

本文不声称分类完整的 automorphism scheme、character scheme、quotient stack 或 derived moduli。

主要结果如下。

1. B1--B6 对 strict DG 同构类集合的贡献恒为

   \[
   5,\ 2,\ 4,\ 4,\ 5,\ 5,
   \qquad\text{总和 }25.
   \]

2. “B7”在一般域上不是单个代数块，而是每个二次域扩张 \(L/k\) 各给一个块 B7(\(L\))，且每个 \(L\) 恰贡献一个 strict DG 类。

3. 因而一般域上所有非零乘法块的贡献是基数

   \[
   \boxed{25+\#\operatorname{QExt}_2(k)},
   \]

   其中 \(\operatorname{QExt}_2(k)\) 是二次域扩张的 \(k\)-同构类集合。

4. 有限域 \(\mathbb F_q\) 恰有一个二次扩张，所以才得到冻结表中的

   \[
   25+1=26.
   \]

因此，“非零块贡献恒为 26”只对有限域成立；它不是任意无限域上的统一结论。

## 1. 定义与模空间层次

### 1.1 非幺 Hochschild 上同调

对 ordered characters \((\lambda,\rho)\)，令

\[
{}_\lambda k_\rho
\]

表示一维 \(B\)-双模：

\[
b\cdot m=\lambda(b)m,\qquad
m\cdot b=\rho(b)m.
\]

非幺 cochain 复形是

\[
C^n_{\mathrm{nu}}(B,{}_\lambda k_\rho)
=\operatorname{Hom}_k(B^{\otimes n},k),
\]

微分为

\[
\begin{aligned}
(\delta\phi)(b_1,\ldots,b_{n+1})
={}&
\lambda(b_1)\phi(b_2,\ldots,b_{n+1})\\
&+\sum_{i=1}^{n}(-1)^i
\phi(b_1,\ldots,b_ib_{i+1},\ldots,b_{n+1})\\
&+(-1)^{n+1}\phi(b_1,\ldots,b_n)\rho(b_{n+1}).
\end{aligned}
\]

本文的 \(HH^3_{\mathrm{nu}}\) 是这个复形的三阶上同调。

### 1.2 域值轨道与 scheme 层次的边界

本文实际计算的是

- **strict DG 同构类集合**：域值点除以域值群，
  \[
  X_B(k)/H_B(k).
  \]

这不能自动升级为 automorphism/character schemes 或 quotient stack 的分类。作为最简单的警告，仿射 GIT 商取不变量环时可能合并不同的 strict 轨道。

在三个一维 \(HH^3\) 纤维中，独立的 \(z\)-伸缩让 \(0\) 与所有非零向量分别成为两个 strict 轨道。但

\[
\mathbb A^1/\!/\mathbb G_m=\operatorname{Spec}k
\]

只有一个仿射商点，因为非零轨道的闭包包含零点。因此本文表中的 \(5,2,5\) 是 **strict \(k\)-rational 轨道数**，不是相应仿射 GIT 商或 quotient stack 的分类结果。

## 2. 七块、characters、\(HH^3\) 与作用

以下 \(\varepsilon\) 表示

\[
\varepsilon(e)=1,\qquad \varepsilon(f)=0.
\]

### 2.1 总表

| 块 | 乘法正规形 | \(\operatorname{Aut}(B)(k)\) | \(k\)-valued characters | ordered-pair 轨道 | 非零 \(HH^3\) | strict 贡献 |
|---|---|---|---|---:|---|---:|
| B1 | \(e^2=e\)，其余积零 | \(g_u(e)=e,\ g_u(f)=uf\) | \(0,\varepsilon\) | 4 | \((0,0)\)，一维 | **5** |
| B2 | \(f^2=e\)，其余积零 | \(g_{a,b}(e)=b^2e,\ g_{a,b}(f)=ae+bf\) | \(0\) | 1 | \((0,0)\)，一维 | **2** |
| B3 | \(e^2=e,\ ef=f\) | \(g_{a,b}(e)=e+af,\ g_{a,b}(f)=bf\) | \(0,\varepsilon\) | 4 | 无 | **4** |
| B4 | \(e^2=e,\ fe=f\) | 同 B3 | \(0,\varepsilon\) | 4 | 无 | **4** |
| B5 | \(e\) 是单位，\(f^2=0\) | \(g_u(e)=e,\ g_u(f)=uf\) | \(0,\varepsilon\) | 4 | \((\varepsilon,\varepsilon)\)，一维 | **5** |
| B6 | \(k\times k\)，\(e,f\) 为本原幂等元 | 常群 \(C_2\)，交换 \(e,f\) | \(0,\pi_e,\pi_f\) | 5 | 无 | **5** |
| B7(\(L\)) | 二次域扩张 \(L/k\) | 可分时 \(C_2\)，纯不可分时平凡 | \(0\) | 1 | 无 | 每个 \(L\) 为 **1** |

这里 B2--B4 中 \(a\in k\)、\(b\in k^\times\)，B1、B5 中 \(u\in k^\times\)。表格只陈述域 \(k\) 上的点；特征二的 B5 与纯不可分 B7 的完整群 scheme 更大，见第 7 节。

### 2.2 全部 \(HH^3\) 秩

对 B1--B5，整数 bar 矩阵的所有非零 Smith 因子都是 \(1\)。所以以下维数在每个特征中都成立。

| 块 | pair \((\chi_L,\chi_R)\) | \(\dim Z^3\) | \(\dim B^3\) | \(\dim HH^3\) |
|---|---|---:|---:|---:|
| B1 | \((0,0)\) | 3 | 2 | **1** |
| B1 | \((0,\varepsilon)\) | 3 | 3 | 0 |
| B1 | \((\varepsilon,0)\) | 3 | 3 | 0 |
| B1 | \((\varepsilon,\varepsilon)\) | 2 | 2 | 0 |
| B2 | \((0,0)\) | 3 | 2 | **1** |
| B3 | \((0,0)\) | 2 | 2 | 0 |
| B3 | \((0,\varepsilon)\) | 3 | 3 | 0 |
| B3 | \((\varepsilon,0)\) | 4 | 4 | 0 |
| B3 | \((\varepsilon,\varepsilon)\) | 2 | 2 | 0 |
| B4 | \((0,0)\) | 2 | 2 | 0 |
| B4 | \((0,\varepsilon)\) | 4 | 4 | 0 |
| B4 | \((\varepsilon,0)\) | 3 | 3 | 0 |
| B4 | \((\varepsilon,\varepsilon)\) | 2 | 2 | 0 |
| B5 | \((0,0)\) | 2 | 2 | 0 |
| B5 | \((0,\varepsilon)\) | 3 | 3 | 0 |
| B5 | \((\varepsilon,0)\) | 3 | 3 | 0 |
| B5 | \((\varepsilon,\varepsilon)\) | 3 | 2 | **1** |

### 2.3 三个一维纤维的精确权

取 cochain 代表：

\[
\begin{aligned}
\theta_1(f,f,f)&=1 &&\text{(B1)},\\
\theta_2(e,f,f)=\theta_2(f,e,f)&=1 &&\text{(B2)},\\
\theta_5(f,f,f)&=1 &&\text{(B5)},
\end{aligned}
\]

其余基张量上的值为零。则在上文的作用约定下，

\[
\begin{aligned}
(g_u,s)[\theta_1]&=s\,u^{-3}[\theta_1],\\
(g_{a,b},s)[\theta_2]&=s\,b^{-4}[\theta_2],\\
(g_u,s)[\theta_5]&=s\,u^{-3}[\theta_5].
\end{aligned}
\]

B2 的加法参数 \(a\) 在 \(HH^3\) 上作用平凡。符号核验给出

\[
g_{a,b}\cdot\theta_2-b^{-4}\theta_2
=-\frac{2a}{b^5}\,\delta(\psi),
\]

其中 \(\delta(\psi)\) 是 \(yyy\) 方向的显式边界；特征二时右侧自动为零。

## 3. ordered character pairs 与稳定子

### 3.1 B1、B3、B4、B5

这四块的两个 characters \(0,\varepsilon\) 都被整个自同构群固定。因此四个 ordered pairs

\[
(0,0),\quad(0,\varepsilon),\quad
(\varepsilon,0),\quad(\varepsilon,\varepsilon)
\]

各自就是一个 pair 轨道。

- B1：\((0,0)\) 上有零/非零两个 \(HH^3\) 轨道，其余三 pair 各一个。
- B3、B4：四个 pair 的 \(HH^3\) 全为零。
- B5：\((\varepsilon,\varepsilon)\) 上有零/非零两个轨道，其余三 pair 各一个。

### 3.2 B2

只有 \((0,0)\) 一个 pair；其一维 \(HH^3\) 给零/非零两个轨道。

### 3.3 B6

\(C_2\) 同时交换 \(\pi_e,\pi_f\)。五个 ordered-pair 轨道是

\[
\begin{aligned}
Q_0&=\{(0,0)\},\\
Q_1&=\{(0,\pi_e),(0,\pi_f)\},\\
Q_2&=\{(\pi_e,0),(\pi_f,0)\},\\
Q_3&=\{(\pi_e,\pi_e),(\pi_f,\pi_f)\},\\
Q_4&=\{(\pi_e,\pi_f),(\pi_f,\pi_e)\}.
\end{aligned}
\]

\(Q_0\) 的 pair 稳定子是 \(C_2\)，其余四个代表的 pair 稳定子平凡。

### 3.4 B7(\(L\))

只有 \((0,0)\)，整个域值群 \(\operatorname{Aut}_{k\text{-alg}}(L)\) 稳定它。

### 3.5 \(H_B(k)=\operatorname{Aut}(B)(k)\times k^\times\) 中的域值稳定子

若某 pair 的 \(HH^3=0\)，唯一类的稳定子为

\[
\operatorname{Stab}_{\operatorname{Aut}(B)(k)}(\chi_L,\chi_R)
\times k^\times_{(z)}.
\]

三个一维纤维的稳定子如下。

| 块与 pair | \(HH^3\) 类 | \(H_B\)-稳定子 |
|---|---|---|
| B1, \((0,0)\) | \(0\) | \(k^\times\times k^\times\) |
| B1, \((0,0)\) | 非零 | \(\{(u,s)\in(k^\times)^2:s=u^3\}\cong k^\times\) |
| B2, \((0,0)\) | \(0\) | \((k\rtimes k^\times)\times k^\times\) |
| B2, \((0,0)\) | 非零 | \(\{(a,b,s)\in k\times(k^\times)^2:s=b^4\}\cong k\rtimes k^\times\) |
| B5, \((\varepsilon,\varepsilon)\) | \(0\) | \(k^\times\times k^\times\) |
| B5, \((\varepsilon,\varepsilon)\) | 非零 | \(\{(u,s)\in(k^\times)^2:s=u^3\}\cong k^\times\) |

B6 的 \(Q_0\) 域值稳定子是 \(C_2\times k^\times\)，其余四轨道的稳定子是 \(k^\times\)。B7(\(L\)) 的域值稳定子是

\[
\operatorname{Aut}_{k\text{-alg}}(L)\times k^\times.
\]

这些只是 \(H_B(k)\) 的子群；本文不据此宣称已经确定相应的 stabilizer group schemes。

## 4. 为什么 B6、B7 的正次 \(HH\) 消失

对有单位的 \(B\)，外部 unitization

\[
B^+=k\cdot1_{\mathrm{ext}}\oplus B
\]

同构于 \(k\times B\)。零 character 的延拓是投影到第一个 \(k\)-因子。相应双模只支撑在 \((k,k)\) 中央幂等块上，所以

\[
HH^n_{\mathrm{nu}}(B,{}_0k_0)=0
\qquad(n>0).
\]

这个论证不要求 \(B/k\) 可分。因此，即使特征二中的 B7(\(L\)) 是纯不可分二次域扩张，它仍然只有零 character，且对应的 \(HH^3\) 仍为零。

还可以完全避开可分性：对零左右作用定义

\[
(h\phi)(b_1,\ldots,b_{n-1})
=\phi(1_B,b_1,\ldots,b_{n-1}).
\]

直接展开 bar 微分得到

\[
\delta h+h\delta=-\operatorname{id}.
\]

所以该 cochain 复形对任意有单位 \(B\) 都可缩。验证器另外在真正的纯不可分一般点

\[
k=\mathbb F_2(a),\qquad
B=k[t]/(t^2-a)
\]

上计算出

\[
\operatorname{rank}\delta_2=2,\qquad
\operatorname{rank}\delta_3=6,\qquad
\dim HH^3=8-2-6=0.
\]

因此 B7 的纯不可分边界不是凭可分性类推，而有独立的链同伦和符号秩证书。

对 B6，外部 unitization 是 \(k^3\)，它是有限可分代数；因此对三个 characters 的任意左右组合，所有正次 Hochschild 上同调都消失。

## 5. 一般域上二维代数块为何不是固定七个

二维非零结合代数的分类可简化如下。

1. 若代数含非零幂等元 \(e\)，则左右乘法 \(L_e,R_e\) 是可交换幂等算子。它们的同时特征空间分解给出 B1、B3、B4，或进入有单位情形。
2. 若没有非零幂等元，则有限维代数是幂零的。二维非零幂零代数满足
   \[
   B^2=ke,\qquad B^3=0,
   \]
   选择 \(f\notin B^2\) 后可归一化为 \(f^2=e\)，即 B2。
3. 二维有单位代数由任意非标量元素生成，因此是
   \[
   k[t]/(q(t)),\qquad \deg q=2.
   \]
   二次多项式的三种几何情形给出重根 B5、分裂互异根 B6，以及不可约二次域 B7(\(L\))。

前六种是固定正规形；第七种随二次域扩张 \(L/k\) 改变。

### 5.1 特征不为二

\[
\operatorname{QExt}_2(k)
\cong
\left(k^\times/(k^\times)^2\right)\setminus\{[1]\},
\]

由非平凡平方类 \([d]\) 对应

\[
k(\sqrt d).
\]

因此：

- \(k\) 代数闭：没有二次域扩张，非零块贡献为 **25**；
- \(k\) 实闭：恰有一个二次扩张，贡献为 **26**；
- \(k=\mathbb Q\)：非平凡平方类无限多，非零块 strict 类也无限多。

### 5.2 特征二

必须分开：

- 可分二次扩张由 Artin--Schreier 类
  \[
  a\in k/\wp(k),\qquad \wp(x)=x^2+x,
  \]
  的非零类参数化，\(\operatorname{Aut}_{k\text{-alg}}(L)\cong C_2\)；
- 纯不可分二次扩张可写成 \(k(\sqrt a)\)，\(a\notin k^2\)。两个参数 \(a,b\) 给同构扩张当且仅当
  \[
  k^2+k^2a=k^2+k^2b.
  \]
  等价地，它们由 \(k/k^2\) 中的一维 \(k^2\)-子空间参数化；其自同构群平凡。

完美特征二域没有纯不可分二次扩张。有限域是完美域，并且只有一个可分二次扩张，故仍只出现一个 B7。

## 6. 小特征边界

### 特征三

- B1--B5 的 Smith 因子仍全为 \(1\)，所以 \(HH^3\) 维数不跳变。
- B1、B5 的权仍是 \(u^{-3}\)。
- 虽然 \(u\mapsto u^3\) 在 scheme 层次是不可分态射，域值非零稳定子仍由方程
  \[
  s=u^3,
  \]
  给出，并作为抽象 \(k\)-点群同构于 \(k^\times\)。这里不声称确定 scheme-theoretic stabilizer。
- 因为 \(s\) 是独立的伸缩参数，非零 \(HH^3\) 向量仍形成一个 strict 轨道。

### 特征二

- B2 的权仍是 \(b^{-4}\)，非零稳定子是 \(s=b^4\) 的图。
- B6 必须用两个本原幂等元表示；不能把奇特征正规形 \(t^2=1\) 原样搬到特征二。
- B5 的域值自同构仍只有 \(f\mapsto uf\)，但完整 Aut scheme 含有 \(\alpha_2\rtimes\mathbb G_m\) 的无穷小方向。
- B7 必须加入纯不可分二次域扩张；其 \(k\)-值 Aut 平凡、\(k\)-值 character 只有零，因此每个这样的 \(L\) 仍只贡献一个 strict \(k\)-rational 类，但完整 Aut/character schemes 未在本文分类。

## 7. scheme 层次的已知警告与本文边界

在三个一维 \(HH^3\) 纤维上：

\[
\mathbb A^1(k)/k^\times=\{0,\ne0\},
\]

所以 strict \(k\)-rational 分类把它们计为两个；但不变量环只给一个仿射商点。这已经说明域值轨道表不能被直接改称 quotient-stack 或 GIT 分类。

此外，完整 character 表示 scheme 可以非约化。B2 是最小例子：若

\[
\chi(e)=x,\qquad \chi(f)=y,
\]

则 character 方程为

\[
x^2=0,\qquad xy=0,\qquad y^2=x,
\]

故坐标环化为

\[
k[y]/(y^3).
\]

它在每个域上只有一个域值点 \(y=0\)，但带有非平凡无穷小结构。

### 7.1 特征二的 B5

令 \(R\) 为交换 \(k\)-代数。若 \(r^2=0\)、\(u\in R^\times\)，则

\[
e\longmapsto e,\qquad
f\longmapsto r e+u f
\]

给出 \(B5_R\) 的自同构，因为在特征二

\[
(r e+u f)^2=r^2e+2ru f=0.
\]

因此完整 Aut scheme 至少含有

\[
\alpha_2\rtimes\mathbb G_m,
\]

而不只是约化的 \(\mathbb G_m\)。对域 \(k\)，\(\alpha_2(k)=0\)，所以域值自同构仍恰为 \(f\mapsto uf\)，本文此前的 strict 轨道数和域值稳定子不变。

B5 的 character 方程也有非约化分支；例如 unit-character 分支含有 \(y^2=0\) 的无穷小方向。本文没有分类 characteristic 2 下完整 Aut scheme 对完整 character/cohomology schemes 的作用，也没有分类其 quotient stack。

### 7.2 纯不可分 B7 的 \(R\)-点公式

设

\[
L=k[t]/(t^2-a),\qquad
\operatorname{char}k=2,\quad a\notin k^2.
\]

对任意交换 \(k\)-代数 \(R\)，一个 \(R\)-值自同构由

\[
t\longmapsto r+u t
\]

给出，其中

\[
u\in R^\times,\qquad
r^2+a(u^2-1)=0.
\]

因此

\[
\underline{\operatorname{Aut}}_k(L)(R)
=
\{(r,u)\in R\times R^\times:
r^2+a(u^2-1)=0\}.
\]

当 \(R=k\) 时，若 \(u\ne1\)，上式会推出

\[
a=\left(\frac{r}{u-1}\right)^2,
\]

矛盾；于是 \(u=1,r=0\)。所以 \(\operatorname{Aut}_{k\text{-alg}}(L)\) 平凡，但其完整 Aut functor 不能从这个 \(k\)-点结论中恢复。

character functor 的 \(R\)-点可写成

\[
\underline{\operatorname{Char}}(L)(R)
\cong
\{(q,\iota):
q^2=q,\ 
\iota:L\to qR
\text{ 是以 }q\text{ 为单位的 }k\text{-代数映射}\}.
\]

它由

\[
\boxed{
\underline{\operatorname{Char}}(L)
\cong
\operatorname{Spec}k\ \sqcup\ \operatorname{Spec}L
}
\]

表示：第一分支是零 character，第二分支是变基后出现的 unital characters。由于不存在 \(k\)-代数嵌入 \(L\to k\)，第二分支没有 \(k\)-点，故

\[
\underline{\operatorname{Char}}(L)(k)=\{0\}.
\]

这解释了为什么 B7(\(L\)) 的 strict \(k\)-rational 贡献仍为 \(1\)，同时又不能把完整 character scheme 当成单个约化点。本文记录上述 \(R\)-点公式，但不分类纯不可分 B7 的完整 Aut/character scheme 作用商或 quotient stack。

## 8. 与 coproduct 分层的接口

在 connected DG free algebras 的范畴中，coproduct 是带微分的自由积。对 minimal 权重 \((1,1,2)\)，可分解等价于把 indecomposable generators 分成两个非空组，使每个生成元的微分只使用自己所在组的字母。

先看每个代数块的基线类

\[
(\chi_L,\chi_R,[\tau])=(0,0,0).
\]

此时 \(z\) 不与次数一部分耦合，故它是

\[
\text{由 }B\text{ 决定的 standard }(1,1)\text{ 因子}
\quad\amalg\quad
(T(z),dz=0).
\]

B1--B6 有六个固定块，每个具体二次域 \(L/k\) 又有一个 B7(\(L\))，所以基线先贡献

\[
6+\#\operatorname{QExt}_2(k)
\]

个可分解类。

剩余可能性来自次数一代数 \(B\) 自身分裂为两个一维理想。B2、B3、B4、B5 与每个域 B7(\(L\)) 都是不可分解代数，因此不能把两个次数一生成元分到不同 coproduct 因子；若把 \(z\) 单独分出，又强制 \(\chi_L=\chi_R=\tau=0\)。所以这些块只有基线可分解。

B1 分解成一维幂等理想与一维零乘法理想。逐个检查其四个非基线正规形，character 或纯 cubic 数据始终只支撑在其中一个理想与 \(z\) 组成的因子上，另一个一维理想独立，因此四个新增类全部可分解。

B6 的两个本原理想为 \(ke,kf\)。在 \(Q_1,Q_2,Q_3\) 中，\(z\) 的非零左/右 character 支撑落在同一个本原理想，故可把该理想与 \(z\) 放在一个因子、另一理想放在另一个因子。交叉轨道

\[
Q_4=\{(\pi_e,\pi_f),(\pi_f,\pi_e)\}
\]

的左右支撑落在不同理想，\(z\) 同时连接两个因子，故不可分解。于是 B6 在基线之外再给三个可分解类。

综上：

\[
\left(6+\#\operatorname{QExt}_2(k)\right)+4+3
=13+\#\operatorname{QExt}_2(k).
\]

逐块表为：

| 块 | 可分解 strict 类 |
|---|---|
| B1 | 5 个全部可分解 |
| B2 | 仅基线 \((0,0,0)\)，1/2 |
| B3 | 仅基线 \((0,0,0)\)，1/4 |
| B4 | 仅基线 \((0,0,0)\)，1/4 |
| B5 | 仅基线 \((0,0,0)\)，1/5 |
| B6 | 4/5；只有不同本原理想上的交叉 pair \(Q_4\) 不可分解 |
| B7(\(L\)) | 每个具体二次域 \(L/k\) 的唯一基线类均可分解 |

所以非零块中

\[
\#\{\text{可分解}\}
=13+\#\operatorname{QExt}_2(k),
\]

而不可分解类的数目恒为

\[
\boxed{12}.
\]

这里 B7 必须逐个二次域类型计数，不能把所有 \(L/k\) 合并成一个抽象“B7”。

## 9. 验证证书

验证器独立完成四层检查：

1. 对 B1--B5 构造整数 \(\delta_2,\delta_3\)，核验 \(\delta_3\delta_2=0\)，计算 17 个 ordered pairs 的 Smith 标准形。
2. 在符号域上核验 strict 分类所用的 \(k\)-点自同构公式，以及三个一维 \(HH^3\) 的精确权 \(u^{-3},b^{-4},u^{-3}\)；另记录但不冒充分类 characteristic 2 的 scheme-level \(R\)-点现象。
3. 在 \(\mathbb F_2(a)[t]/(t^2-a)\) 的纯不可分一般点核验 \(\operatorname{rank}\delta_2=2\)、\(\operatorname{rank}\delta_3=6\)。
4. 在 \(\mathbb F_2,\mathbb F_3,\mathbb F_5,\mathbb F_7\) 上直接枚举 \(GL_2\)、algebra automorphisms、characters、ordered-pair 轨道、bar ranks 和稳定子阶，四次都得到

   \[
   (5,2,4,4,5,5,1),\qquad\text{总和 }26.
   \]

复现命令：

```powershell
python .\CodexAIGC.verify_infinite_nonzero_blocks.py
python .\CodexAIGC.verify_infinite_nonzero_blocks.py --check
```

证书边界：

- 已证明：所有域上的 B1--B6 strict \(k\)-rational 轨道；每个二次域块 B7(\(L\)) 的 strict \(k\)-rational 轨道；它们在 \(H_B(k)\) 中的稳定子群；特征二、三的域值边界；coproduct 计数。
- 已记录：B5 的 \(\alpha_2\rtimes\mathbb G_m\) 无穷小自同构方向、纯不可分 B7 的 Aut/Char \(R\)-点公式。
- 未声称：完整 Aut/character schemes 的作用分类、scheme-theoretic stabilizers、quotient stacks、非约化或 derived moduli。
