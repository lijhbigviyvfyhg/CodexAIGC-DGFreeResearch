# 零乘法块：任意特征的秩二商与秩一稠密开分类

## 1. 结果定位

本文件研究 `(1,1,2)` 型 connected DG free algebra

\[
A=T(x,y,z),\qquad |x|=|y|=1,\quad |z|=2
\]

的零乘法 minimal 块

\[
d(x)=d(y)=0,\qquad d(z)=\tau\in V^{\otimes3},\qquad V=kx\oplus ky.
\]

因为此时任意二次词平移 `z -> gamma z+h(x,y)` 都满足 `d(h)=0`，所以 `h` 不改变 `tau`。严格 DG 同构问题因而化成

\[
G=\operatorname{GL}(V)\times\mathbb G_m
\]

在 $V^{\otimes3}$ 上的对角作用

\[
(g,s)\cdot\tau=s\,g^{\otimes3}\tau .
\]

DG 坐标变换可能把 `g,s` 写成逆元，但所得轨道关系相同。

下面先在**任意特征**给出秩二稠密开集的完备四维分类；再在特征不为 `3` 时给出秩一边界的一个三参数稠密开分类。这仍不是整个八维张量空间的分类。

### 评级

| 结果 | 重要性 | 与总目标相关度 | 状态 |
|---|---:|---:|---|
| 任意特征的秩二开集商显式等于 `A^4` | A | A | 已证明，`F_2/F_3` 完全穷举复核 |
| 秩零边界化成 binary cubic 分类 | B+ | A- | 精确归约，已有外部文献 |
| 秩一边界的三参数稠密开切片 | A- | A | 已证明、已程序复核 |
| 秩一退化子层的完整分类 | A | A | **OPEN** |
| 特征 `3` 的秩一与秩零边界分类 | A- | A | **OPEN** |

## 2. 三个自然收缩与二元三次型

固定一个只记录收缩位置的二维空间 $M=k e_a\oplus k e_b$。对 $\tau\in V^{\otimes3}$ 定义

\[
\begin{aligned}
a(\tau)&=(\mathrm{id}\otimes\wedge)(\tau)
       \in V\otimes\det V,\\
b(\tau)&=(\text{保留第二槽、对第一和第三槽作}\ \wedge)(\tau)
       \in V\otimes\det V.
\end{aligned}
\]

把它们作为两列，得到

\[
W_\tau:M\longrightarrow V\otimes\det V,\qquad
W_\tau(e_a)=a(\tau),\quad W_\tau(e_b)=b(\tau).
\]

第三种收缩不是新数据：依符号约定满足 `a-b+c=0`。因此 mixed-symmetry 部分正好由 `a,b` 两个二维向量记录。

设 `rho=(123)` 循环三个 tensor slots。若 `char(k) != 3`，定义循环平均

\[
f_\tau=\frac{1+\rho+\rho^2}{3}\tau.
\]

在二维情形，长度三的循环轨道就是相同 `0/1` 多重集的全排列轨道，所以

\[
f_\tau\in\operatorname{Sym}^3V.
\]

注意这里只除以 `3`，不除以 `2`；故该构造在特征 `2` 中仍完全有效。

## 3. 线性分解定理

### 定理 3.1

若 `char(k) != 3`，则映射

\[
\Phi:V^{\otimes3}\longrightarrow
\operatorname{Sym}^3V\oplus
(V\otimes\det V)\oplus(V\otimes\det V),
\qquad
\tau\longmapsto(f_\tau,a(\tau),b(\tau))
\]

是 `GL(V)`-模同构。

### 坐标证书

取基 `e_0,e_1`，并按

```text
000,001,010,011,100,101,110,111
```

排列 `tau_ijk`。写二元三次型的四个对称坐标为

\[
(f_{000},f_{001},f_{011},f_{111}).
\]

则

\[
\begin{aligned}
f_{000}&=\tau_{000},&
3f_{001}&=\tau_{001}+\tau_{010}+\tau_{100},\\
3f_{011}&=\tau_{011}+\tau_{101}+\tau_{110},&
f_{111}&=\tau_{111},\\
a_0&=\tau_{001}-\tau_{010},&a_1&=\tau_{101}-\tau_{110},\\
b_0&=\tau_{001}-\tau_{100},&b_1&=\tau_{011}-\tau_{110}.
\end{aligned}
\]

从八个 `tau` 坐标到

```text
(f000,3f001,a0,b0,3f011,a1,b1,f111)
```

的整数矩阵行列式为 `9`。其逆变换为

\[
\begin{aligned}
\tau_{001}&=f_{001}+(a_0+b_0)/3,\\
\tau_{010}&=f_{001}+(-2a_0+b_0)/3,\\
\tau_{100}&=f_{001}+(a_0-2b_0)/3,\\
\tau_{011}&=f_{011}+(-a_1+2b_1)/3,\\
\tau_{101}&=f_{011}+(2a_1-b_1)/3,\\
\tau_{110}&=f_{011}-(a_1+b_1)/3,
\end{aligned}
\]

并保留 `tau000=f000, tau111=f111`。这同时证明同构性，并解释为何特征 `3` 是本切片唯一排除的特征。

## 4. 秩二开集及四个完备不变量

定义 `G`-稳定稠密开集

\[
\Omega=\{\tau\in V^{\otimes3}:\operatorname{rank}W_\tau=2\}.
\]

固定 \(V,M\) 的有序基，把 \(W_\tau\) 写成二阶矩阵。原群作用通过
满同态

\[
(g,s)\longmapsto h=s\det(g)\,g
\]

化成有效群 \(H=\operatorname{GL}_2\) 的作用

\[
\rho(h)\tau=(\det h)^{-1}h^{\otimes3}\tau.
\]

其核是
\[
\{(\lambda I,\lambda^{-3}):\lambda\in k^\times\},
\]
并且两个 wedge 收缩直接给出任意特征均成立的等变式

\[
W_{\rho(h)\tau}=hW_\tau.
\]

对 \(\tau\in\Omega\) 定义**普适规范张量**

\[
\boxed{
N_\tau=\rho(W_\tau^{-1})\tau
=\det(W_\tau)(W_\tau^{-1})^{\otimes3}\tau.
}
\]

它满足 \(W_{N_\tau}=I_2\)。令

\[
\mathcal S=W^{-1}(I_2)\subset V^{\otimes3}.
\]

这是一个四维仿射线性子空间。更明确地，以
\((A,P,Q,D)\in k^4\) 为自由坐标时，

\[
\mathcal S=
\left\{
(A,P,P-1,Q+1,P,Q,Q,D):A,P,Q,D\in k
\right\},
\]

其中八个位置仍按
\((000,001,010,011,100,101,110,111)\) 排列。

### 定理 4.1（任意特征的秩二分类）

对任意域 \(k\) 和任意 \(\tau,\tau'\in\Omega(k)\)，下列条件等价：

1. \(\tau,\tau'\) 在
   \(\operatorname{GL}(V)\times k^\times\) 下同轨；
2. \(N_\tau=N_{\tau'}\in\mathcal S(k)\)。

而且

\[
\boxed{
\Omega/(\operatorname{GL}(V)\times\mathbb G_m)
\simeq\mathcal S\simeq\mathbb A_k^4
}
\]

既是 \(k\)-点轨道分类，也是几何商。这里没有除以 \(2\) 或 \(3\)，
所以包括特征 \(2\) 和特征 \(3\)。

### 证明

若 \(\tau'=\rho(h)\tau\)，则 \(W_{\tau'}=hW_\tau\)，故

\[
\begin{aligned}
N_{\tau'}
&=\rho((hW_\tau)^{-1})\rho(h)\tau\\
&=\rho(W_\tau^{-1})\tau=N_\tau.
\end{aligned}
\]

反之，若 \(N_\tau=N_{\tau'}\)，则

\[
\tau=\rho(W_\tau)N_\tau,\qquad
\tau'=\rho(W_{\tau'})N_\tau,
\]

所以 \(\tau'=\rho(W_{\tau'}W_\tau^{-1})\tau\)。最后，映射

\[
\Omega\longrightarrow\mathcal S\times\operatorname{GL}_2,
\qquad \tau\longmapsto(N_\tau,W_\tau)
\]

是正则同构，逆映射为 \((N,W)\mapsto\rho(W)N\)。有效群只在第二
因子作左平移，故得到所述几何商。

### 4.2 特征不为三时的 binary-cubic 坐标

下面重新假设 \(\operatorname{char}(k)\ne3\)。此时第 3 节的线性分解
把普适切片 \(\mathcal S\) 进一步识别成
\(\operatorname{Sym}^3M\)。

令

\[
D_\tau=\det(W_\tau).
\]

内在地，$D_\tau$ 取值于 $(\det V)^{\otimes3}\otimes(\det M)^*$；只有同时固定 $V$ 的体积坐标和 $M$ 的有序基后，$D_\tau$ 本身才写成标量。下面的乘积会消去全部 $\det V$ 扭转，并用固定的 $M$ 基消去 $(\det M)^*$。定义规范化三次型

\[
\boxed{
F_\tau
=D_\tau\,\operatorname{Sym}^3(W_\tau^{-1})(f_\tau)
\in\operatorname{Sym}^3M.
}
\]

这里把 `W_tau^{-1}` 作用于 `V` 时会产生 `(det V)^(-1)`，三次张量所得的 `(det V)^(-3)` 正好被 `D_tau` 抵消，所以公式与 `V` 的基无关。

### 推论 4.2（binary-cubic 完备坐标）

设 `char(k) != 3`。对任意 `tau,tau' in Omega(k)`，下列条件等价：

1. `tau` 与 `tau'` 在 `GL(V) x k^times` 下同轨；
2. `F_tau=F_tau' in Sym^3 M`。

而且不变量映射给出几何商

\[
\boxed{
\Omega/(\operatorname{GL}(V)\times\mathbb G_m)
\simeq \operatorname{Sym}^3M\simeq\mathbb A^4_k.
}
\]

这里的群作用有一维无效核

\[
K=\{(\lambda I,\lambda^{-3}):\lambda\in k^\times\},
\]

所以有效群维数为 `5-1=4`，与 `dim Omega-dim A^4=8-4` 一致。

还可以把有效作用统一写成一个普通的 \(\operatorname{GL}_2\) 作用。令

\[
h=s\det(g)\,g.
\]

则 \((g,s)\mapsto h\) 是满同态，核正是 \(K\)，并且

\[
s\operatorname{Sym}^3(g)
=(\det h)^{-1}\operatorname{Sym}^3(h).
\]

因此在分解坐标 \((f,W)\) 中，有效群 \(H=\operatorname{GL}_2\)
的作用为

\[
h\cdot(f,W)
=\bigl((\det h)^{-1}\operatorname{Sym}^3(h)f,\ hW\bigr).
\]

这个改写也用于下文的秩一边界。

### 推论 4.2 的坐标证明

在固定基下，把 `W_tau` 看成二阶矩阵。若

\[
\tau'=s\,g^{\otimes3}\tau,
\]

则直接由 wedge 的变换律得到

\[
f_{\tau'}=s\operatorname{Sym}^3(g)f_\tau,\qquad
W_{\tau'}=s\det(g)\,gW_\tau,\qquad
D_{\tau'}=s^2\det(g)^3D_\tau.
\]

代入定义后所有 `s` 与 `det(g)` 因子抵消，故 `F_tau'=F_tau`。

反之，设 `F_tau=F_tau'`，并写 `W=W_tau, W'=W_tau'`。取

\[
g=W'W^{-1},\qquad s=\frac{\det W}{\det W'}.
\]

于是 `s det(g)=1`，从而 `s det(g)gW=W'`；`F` 相等又给出

\[
f_{\tau'}=s\operatorname{Sym}^3(g)f_\tau.
\]

定理 3.1 的线性分解遂推出 $\tau'=s g^{\otimes3}\tau$。

更明确地，每个轨道唯一交于切片

\[
W=I_2.
\]

交点的对称部分正是 `F_tau`。映射

\[
\tau\longmapsto(F_\tau,W_\tau)
\]

把 `Omega` 正则同构为 `Sym^3(M) x GL_2`；有效群只在第二因子上作左平移。这证明的不只是点集双射，也是几何商陈述。

## 5. `F_2/F_3` 的完全穷举交叉核验

普适切片定理在曾被排除的特征三中也可直接穷举。对 `F_2` 的全部
`2^8` 个张量和 `F_3` 的全部 `3^8` 个张量逐一计算 `W,N`，得到：

| 域 | 全部张量 | `GL_2` 阶 | 秩二张量 | 秩二轨道 | 每轨道大小 | 切片点数 |
|---|---:|---:|---:|---:|---:|---:|
| `F_2` | 256 | 6 | 96 | 16 | 6 | `2^4=16` |
| `F_3` | 6,561 | 48 | 3,888 | 81 | 48 | `3^4=81` |

在两种域上，每个 `N_tau` 纤维都逐元素等于一个有效 `GL_2` 轨道，
而所有规范张量恰好穷尽仿射切片 `W=I_2`。因此特征三的秩二结论
并非从一般公式外推，而有完整有限模型交叉核验。

因为 `3=1` 于 `F_2`，binary-cubic 推论也适用。完整扫描还得到：

| 项目 | 精确值 |
|---|---:|
| `GL2(F2)` 阶 | 6 |
| `rank(W)=2` 张量数 | 96 |
| 秩二轨道数 | 16 |
| 每个轨道大小 | 6 |
| `F_tau in Sym^3(F2^2)` 的可能值 | `2^4=16` |

每一个 `F_tau` 纤维都逐元素验证为一个完整群轨道。这也从旧的零块总数 `52` 中识别出 `16` 个属于秩二稠密开集的轨道。

同一次穷举给出完整秩分层：

| `rank(W)` | 张量数 | 轨道数 | 轨道大小分布 |
|---:|---:|---:|---|
| 0 | 16 | 6 | `1:2, 2:1, 3:2, 6:1` |
| 1 | 144 | 30 | `3:12, 6:18` |
| 2 | 96 | 16 | `6:16` |
| 合计 | 256 | 52 | — |

所以旧零块的 `52` 类与新切片完全协调；其中尚待一般域理论处理的秩一边界，在 `F_2` 上恰贡献 `30` 类。

普适规范张量另外在 `F_2,F_3,F_5,F_7,F_11` 上各完成 400 组确定性伪随机测试，逐项检查 `W` 的有效群等变性、`N_tau` 不变性、切片逆映射和同轨反推。binary-cubic 分解与秩一公式则在 `F_2,F_5,F_7,F_11` 上各完成 400 组测试，检查：

- 八坐标分解与重构；
- `f,W,D` 的协变公式；
- `F_tau` 的群不变性；
- 从相同规范形与两个任意可逆 `W` 重构张量后，显式求出连接它们的 `(g,s)`。
- 秩一稳定子作用的四个坐标公式、\(I,J\) 不变性，以及
  \((1,I,0,J)\) 正规化与两张行方向图的过渡式。

这些有限域测试是公式的独立回归证书；一般域定理本身由上节恒等式证明，并不依赖随机检验。

## 6. 边界分层与尚未完成的分类

秩 `rank(W_tau)` 是轨道不变量，故边界分为两层。

本节除最后的“特征三”段外先假设 `char(k) != 3`；只有在这一假设下，秩零、秩一张量才使用第 3 节的 binary-cubic 直和坐标。

### 秩零

`W_tau=0` 时，定理 3.1 给出 `tau=f_tau in Sym^3 V`。因此该层精确化成

\[
\operatorname{Sym}^3V/(\operatorname{GL}(V)\times\mathbb G_m),
\]

也就是 binary cubic forms 的换元与总体尺度分类。零张量需单列；非零部分可射影化。Cremona 给出了特征不为 `2,3` 时 binary cubic 的 `GL_2/SL_2` 等价判据；复数域上的轨道闭包与等变结构也已有系统研究。它们只处理本问题的秩零边界，不能代替整个 $V^{\otimes3}$ 的对角轨道分类。

### 秩一

若 `rank(W_tau)=1`，可写

\[
W_\tau=u\otimes r,\qquad 0\ne u\in V\otimes\det V,\quad
0\ne r\in M^*.
\]

群作用只改变左因子 `u`，所以

\[
[r]\in\mathbb P(M^*)\simeq\mathbb P^1
\]

是一个立即可见的连续不变量。下文解决剩余稳定子作用的一个稠密开子层；退化子层仍待分析，所以本包**没有**声称完成整个秩一层分类。

不过，秩一层本身还有一个可完整分类的稠密开子层。先在
\([r_0:r_1]\) 的标准仿射图 \(r_0\ne0\) 中写

\[
r=(1,t),\qquad W_\tau=u(1,t).
\]

用有效群 \(H\) 把 \(u\) 送到 \(e_0\) 后，得到

\[
W_0=e_0(1,t).
\]

它的稳定子是

\[
P=\left\{
h=\begin{pmatrix}1&a\\0&b\end{pmatrix}:a\in k,\ b\in k^\times
\right\}.
\]

把对称张量写成

\[
f=Ae_0^3+B\,\operatorname{sym}(e_0^2e_1)
 +C\,\operatorname{sym}(e_0e_1^2)+Ee_1^3,
\]

其中 \(B,C\) 是对称 tensor 坐标，而不是把二项式系数吸收后的
polynomial 坐标。由
\((\det h)^{-1}\operatorname{Sym}^3(h)\) 直接展开，\(P\) 的作用为

\[
\begin{aligned}
A'&=b^{-1}(A+3aB+3a^2C+a^3E),\\
B'&=B+2aC+a^2E,\\
C'&=b(C+aE),\\
E'&=b^2E.
\end{aligned}
\]

在开集 \(E\ne0\) 上定义

\[
I=B-\frac{C^2}{E},\qquad
K=A-\frac{3BC}{E}+\frac{2C^3}{E^2},\qquad
J=K^2E.
\]

直接代入得到 \(I'=I,\ K'=K/b,\ J'=J\)。若再要求 \(K\ne0\)，
取

\[
a=-C/E,\qquad b=K
\]

便得到唯一正规形

\[
\boxed{(A,B,C,E)=(1,I,0,J),\qquad J\ne0.}
\]

唯一性也很直接：保持 \(C=0,E\ne0\) 强迫 \(a=0\)，再保持 \(A=1\)
强迫 \(b=1\)。因此在每个固定行方向上，\(EK\ne0\) 子层的完备
不变量是 \((I,J)\)；在当前行方向仿射图内，商为

\[
\mathbb A^1_t\times\mathbb A^1_I\times\mathbb G_{m,J}.
\]

这里的归一化参数 \(a=-C/E,\ b=K\) 在 \(EK\ne0\) 开集上都是
正则函数，逆映射是正规形切片的包含。因此上述陈述也是几何商，
不是只对 \(k\)-点选择代表。

另一个 \(r_1\ne0\) 图有完全平行的公式。在重叠处令
\(s=t^{-1}\)，并选取把第一图规范矩阵送到第二图规范矩阵的 lift

\[
h=\operatorname{diag}(t^{-1},1).
\]

把 \((\det h)^{-1}\operatorname{Sym}^3(h)\) 作用到 \(f\)，得到

\[
s=t^{-1},\qquad I_1=t^{-1}I_0,\qquad
K_1=t^{-2}K_0,\qquad J_1=t^{-3}J_0.
\]

所以两个局部商及其扭转已经显式粘合；它一般不是未经扭转的
\(\mathbb P^1\times\mathbb A^1\times\mathbb G_m\) 直积。公式仍只要求
\(\operatorname{char}(k)\ne3\)，所以在特征 \(2\) 中照样成立，此时
整数系数 \(2,3\) 按域的特征化简。

剩余退化子层是 \(E=0\) 或 \(K=0\)。它们具有更大的稳定子，当前仍为
**OPEN**；因此上述定理是秩一层的稠密开分类，而非整个秩一层分类。

### 特征三

特征 `3` 时第 3 节的坐标矩阵行列式消失，循环平均不再是投影，所以 binary-cubic 分解和上述秩一 `(I,J)` 坐标不能直接使用。但秩二层已经由普适规范张量 `N_tau` 完成分类；保持开放的只是秩零、秩一边界，它们需要使用非半单 `S_3`-模过滤或另一套坐标。

## 7. 与相关文献的准确关系

- J. E. Cremona, [On the equivalence of binary cubic forms](https://arxiv.org/abs/2212.02120)：直接相关于秩零边界；文章的主要等价判据假设特征不为 `2,3`。
- A. C. Lőrincz, C. Raicu, J. Weyman, [Equivariant D-modules on binary cubic forms](https://arxiv.org/abs/1712.09932)：研究复数域 binary cubic 的 `GL_2` 轨道几何，同样只覆盖秩零边界。
- A. Anisimov, [On stability of diagonal actions and tensor invariants](https://arxiv.org/abs/1101.0053)：提供对角群作用与 tensor invariants 的一般背景，但不包含这里的显式四参数切片。
- 三量子位文献通常除以 `GL_2^3` 的三个独立换基；本问题只允许同一个 `GL_2` 同时作用三个 slots，二者不能混同。

## 8. 复现

在本目录运行：

```powershell
python .\CodexAIGC.verify_infinite_zero_block.py
python .\CodexAIGC.verify_infinite_zero_block.py --check-only
```

第一条重算并写出证书；第二条逐字节比较冻结证书，并核验定理、程序与证书的 SHA256/bytes 声明。程序只使用 Python 标准库。

## 9. 结论边界

已经完成的是：任意域上零乘法块 `rank(W)=2` 稠密开集的严格 DG 同构分类（商为四维仿射空间），以及在 `char(k) != 3` 时秩一层 `EK != 0` 子集的唯一三参数局部正规形和两图粘合。

仍未完成的是：

1. `rank(W)=1` 中 `E=0` 或 `K=0` 退化子层的完备正规形与稳定子；
2. binary cubic 边界在所有小特征和任意非代数闭域上的统一表；
3. 特征 `3` 的秩零、秩一替代分解；
4. 把边界分层与 coproduct/不可分解判据连接起来。

这些边界被明确保留，不能把本定理外推成整个无限域零块的完成分类。
