# 权重 (1,1,3)：任意有限域上的严格 DG 同构类计数

日期：2026-08-26  
设 \(k=\mathbf F_q\)，
\[
A=T(U\oplus kz),\qquad \dim_kU=2,\qquad |U|=1,\quad |z|=3.
\]
只讨论保持单位和内部次数的严格 DG 代数同构。所有新产物均在本隔离目录内；没有修改上级 README、ledger、数据库或 session。

## Material Passport

- Origin Skill: experiment-agent
- Origin Mode: validate
- Origin Date: 2026-08-26
- Verification Status: VERIFIED
- Version Label: validation_v1
- Upstream Dependencies: profile_11r_framework；f2_113_classification；zero_block_burnside（全部只读）
- Reproducibility Verdict: REPRODUCIBLE（确定性整数/有限域计算，重跑精确一致）

## 1. 定义、输入定理与结论等级

**非幺 character** 是不要求保单位的代数同态 \(\chi:B\to k\)，零映射也算 character。对有序 pair \((\chi_L,\chi_R)\)，令
\[
C^n_{\rm nu}(B,{}_{\chi_L}k_{\chi_R})
=\operatorname{Hom}_k(B^{\otimes n},k),
\]
\[
\begin{aligned}
(\delta_nf)(b_1,\ldots,b_{n+1})={}&
\chi_L(b_1)f(b_2,\ldots,b_{n+1})\\
&+\sum_{i=1}^{n}(-1)^i
f(b_1,\ldots,b_ib_{i+1},\ldots,b_{n+1})\\
&+(-1)^{n+1}f(b_1,\ldots,b_n)\chi_R(b_{n+1}).
\end{aligned}
\]
其上同调记作 \(HH^n_{\rm nu}\)。

只读复用的统一 (1,1,r) 定理给出：\(r=3\) 时每个微分自动 minimal，严格 DG 同构类精确等于
\[
\coprod_{[B]}
\left[
\coprod_{(\chi_L,\chi_R)\in\operatorname{Char}(B)^2}
HH^4_{\rm nu}(B,{}_{\chi_L}k_{\chi_R})
\right]\Big/(\operatorname{Aut}(B)\times k^\times),
\]
其中 \(B=U^\vee\) 是二维结合非幺代数。

- **PROVED**：零块四张量 Burnside 求和及模 \(6\) PORC 闭式。
- **PROVED**：七个非零块的全部 ordered pairs、\(HH^4\) 与 \(\operatorname{Aut}\times k^\times\) 贡献。
- **COMPUTED-EXACT**：\(q=2,3,4,5,7,8,9\) 的逐群元素独立复算；三个扩域均用实际本域算术。
- **未声称**：其他权重、quasi-isomorphism、coproduct 唯一性或一般 cancellation。

## 2. 主定理

令 \(N_0(q)\) 为零乘法块轨道数，包含零张量。则
\[
\boxed{
\begin{array}{ll}
q\equiv2\pmod6:&
q^{12}+q^{11}+2q^{10}+2q^9+3q^8+3q^7+5q^6+6q^5+6q^4+7q^3+6q^2+5q+6,\\[1mm]
q\equiv4\pmod6:&
q^{12}+q^{11}+2q^{10}+2q^9+3q^8+3q^7+5q^6+6q^5+6q^4+9q^3+8q^2+7q+8,\\[1mm]
q\equiv1\pmod6:&
q^{12}+q^{11}+2q^{10}+2q^9+3q^8+3q^7+6q^6+7q^5+9q^4+12q^3+11q^2+9q+11,\\[1mm]
q\equiv3,5\pmod6:&
q^{12}+q^{11}+2q^{10}+2q^9+3q^8+3q^7+6q^6+7q^5+9q^4+10q^3+9q^2+7q+9.
\end{array}}
\]
有限域阶不可能为 \(0\pmod6\)。七个非零块贡献恒为
\[
\boxed{(5,2,4,4,5,5,1),\qquad\text{总和 }26.}
\]
因此全部严格 DG 同构类数为
\[
\boxed{N_{113}(q)=N_0(q)+26.}
\]
没有额外 nonminimal 层，因为次数已强制 indecomposable differential 为零。

| \(q\) | \(N_0(q)\) | 非零七块 | \(N_{113}(q)\) |
|---:|---:|---:|---:|
| 2 | 11,072 | 26 | **11,098** |
| 3 | 899,481 | 26 | **899,507** |
| 4 | 23,867,620 | 26 | **23,867,646** |
| 5 | 317,935,269 | 26 | **317,935,295** |
| 7 | 16,484,886,569 | 26 | **16,484,886,595** |
| 8 | 79,783,489,454 | 26 | **79,783,489,480** |
| 9 | 321,706,164,069 | 26 | **321,706,164,095** |

\(q=2\) 与既有全枚举一致；其余六行由本包独立重算。

## 3. 零乘法块的 Burnside 证明

零代数只有零 character，bar differentials 均为零，故
\[
HH^4_{\rm nu}(B,k)=U^{\otimes4}.
\]
平移 \(z\mapsto z+h\) 也不改变 \(\tau\)。零块正是
\[
W=U^{\otimes4}
\quad\text{在}\quad
G_q=GL(U)\times\mathbf F_q^\times
\]
下的轨道，作用为 \((g,c)\tau=c\,g^{\otimes4}\tau\)。Burnside 引理给出
\[
N_0(q)=\frac1{|G_q|}\sum_{(g,c)\in G_q}
q^{\dim\ker(cg^{\otimes4}-I_{16})},
\qquad |G_q|=q(q-1)^3(q+1).
\]

### 3.1 四种有理共轭型

| 类型 | 共轭类数 | 每类大小 |
|---|---:|---:|
| 标量 \(aI\) | \(q-1\) | 1 |
| Jordan \(aJ_2(1)\) | \(q-1\) | \(q^2-1\) |
| 分裂半单、两特征值不同 | \((q-1)(q-2)/2\) | \(q(q+1)\) |
| 不可约二次半单 | \(q(q-1)/2\) | \(q(q-1)\) |

标量型贡献为
\[
S_{\rm sc}=(q-1)(q^{16}+q-2).
\]
整数矩阵 \(J_2(1)^{\otimes4}-I_{16}\) 的非零 Smith 因子为
\[
1,1,1,1,1,1,1,1,2,2.
\]
故其核维数
\[
\kappa=\begin{cases}8,&\operatorname{char}k=2,\\6,&\operatorname{char}k\ne2,\end{cases}
\]
且
\[
S_{\rm J}=(q-1)(q^2-1)(q^\kappa+q-2).
\]

### 3.2 分裂半单型

写特征值为 \(a,ar\)，\(r\ne1\)。四张量相对权重和重数是
\[
1,r,r^2,r^3,r^4
\quad\text{和}\quad
1,4,6,4,1.
\]
对所有 \(c\) 的固定点和为
\[
\begin{array}{c|c}
\operatorname{ord}(r)&F\\ \hline
2&2q^8+q-3\\
3&q^6+2q^5+q-4\\
4&q^6+2q^4+q^2+q-5\\
>4&q^6+2q^4+3q-6.
\end{array}
\]
令
\[
n_2=\mathbf1_{2\mid q-1},\qquad
n_3=2\mathbf1_{3\mid q-1},\qquad
n_4=2\mathbf1_{4\mid q-1}.
\]
参数 \((a,r)\) 把每个共轭类计数两次，故
\[
S_{\rm sp}=\frac{q(q+1)(q-1)}2
\left[n_2F_2+n_3F_3+n_4F_4+
(q-2-n_2-n_3-n_4)F_{>4}\right].
\]

### 3.3 不可约半单型

设特征值为 \(\alpha,\alpha^q\in\mathbf F_{q^2}\)，令
\(\rho=\alpha^{q-1}\)。它位于阶 \(q+1\) 的 norm-one 循环群。四张量权重
\[
w_k=\alpha^4\rho^k,\qquad 0\le k\le4
\]
满足 \(w_k^q=w_{4-k}\)。中间权重总在 \(\mathbf F_q\) 中；额外本域权重只发生于 \(\operatorname{ord}(\rho)=2,4\)。相应标量和为
\[
I_2=2q^8+q-3,\qquad
I_4=q^6+q^2+q-3,\qquad
I_{\rm g}=q^6+q-2.
\]
不可约类总数为 \(q(q-1)/2\)，其中
\[
C_2=\begin{cases}(q-1)/2,&q\text{ 奇},\\0,&q\text{ 偶},\end{cases}
\qquad
C_4=\begin{cases}q-1,&4\mid q+1,\\0,&\text{否则}.\end{cases}
\]
映射 \(\alpha\mapsto\alpha^{q-1}\) 每根纤维有 \(q-1\) 个元素，再除 Frobenius 二元轨道即可。于是
\[
S_{\rm ir}=q(q-1)
\left[C_2I_2+C_4I_4+
\left(\frac{q(q-1)}2-C_2-C_4\right)I_{\rm g}\right].
\]

### 3.4 PORC 化简

\[
N_0(q)=
\frac{S_{\rm sc}+S_{\rm J}+S_{\rm sp}+S_{\rm ir}}
{q(q-1)^3(q+1)}.
\]
模 4 的依赖因
\[
F_4-F_{>4}=(q-1)^2,\qquad
I_4-I_{\rm g}=(q-1)(q+1)
\]
而相消。三阶比值存在时，高支比低支增加
\[
2(q+1)(q^2+1).
\]
结合特征 2 的 Jordan 秩下降，即得四支模 6 多项式。形式证书对每个次数至多 17 的分子恒等式使用 18 个精确有理整数点，故不是浮点拟合。

## 4. 七个非零块的 \(HH^4\)

### 4.1 正规形

| 块 | 乘法正规形 | characters | \(|\operatorname{Aut}(B)|\) |
|---|---|---|---:|
| B1 | \(e^2=e\)，其余零 | \(0,\epsilon\) | \(q-1\) |
| B2 | \(f^2=e\)，其余零 | \(0\) | \(q(q-1)\) |
| B3 | \(e^2=e,ef=f\) | \(0,\epsilon\) | \(q(q-1)\) |
| B4 | \(e^2=e,fe=f\) | \(0,\epsilon\) | \(q(q-1)\) |
| B5 | dual numbers | \(0,\epsilon\) | \(q-1\) |
| B6 | \(\mathbf F_q\times\mathbf F_q\) | \(0,\pi_1,\pi_2\) | 2 |
| B7 | \(\mathbf F_{q^2}\) | \(0\) | 2 |

其中 \(\epsilon(e)=1,\epsilon(f)=0\)。

### 4.2 B1--B5 的全部 ordered pairs

三元组表示
\((\operatorname{rank}\delta_3,\operatorname{rank}\delta_4,\dim HH^4)\)。

| 块 | pair | 三元组 |
|---|---|---:|
| B1 | \((0,0)\) | \((5,10,1)\) |
| B1 | \((0,\epsilon)\) | \((5,11,0)\) |
| B1 | \((\epsilon,0)\) | \((5,11,0)\) |
| B1 | \((\epsilon,\epsilon)\) | \((6,10,0)\) |
| B2 | \((0,0)\) | \((5,10,1)\) |
| B3 | \((0,0)\) | \((6,10,0)\) |
| B3 | \((0,\epsilon)\) | \((5,11,0)\) |
| B3 | \((\epsilon,0)\) | \((4,12,0)\) |
| B3 | \((\epsilon,\epsilon)\) | \((6,10,0)\) |
| B4 | \((0,0)\) | \((6,10,0)\) |
| B4 | \((0,\epsilon)\) | \((4,12,0)\) |
| B4 | \((\epsilon,0)\) | \((5,11,0)\) |
| B4 | \((\epsilon,\epsilon)\) | \((6,10,0)\) |
| B5 | \((0,0)\) | \((6,10,0)\) |
| B5 | \((0,\epsilon)\) | \((5,11,0)\) |
| B5 | \((\epsilon,0)\) | \((5,11,0)\) |
| B5 | \((\epsilon,\epsilon)\) | \((5,10,1)\) |

17 对整数矩阵 \(\delta_3,\delta_4\) 的每个非零 Smith 因子都是 1，且 \(\delta_4\delta_3=0\)，所以任意域上均不降秩。

### 4.3 二次 étale 块

B6 与 B7 的 external unitization 都是有限可分 \(\mathbf F_q\)-代数，故任意 ordered pair 的正次 Hochschild 上同调为零。

B6 的九个 ordered pairs 在因子交换下有五轨道：
\[
(0,0),\ (0,\pi_1),\ (\pi_1,0),\
(\pi_1,\pi_1),\ (\pi_1,\pi_2).
\]
B7 没有非零 \(\mathbf F_q\)-值 character，只有 \((0,0)\)。

特征 2 时，独立程序使用
\[
t^2=t\quad\text{表示 B6},\qquad
t^2+t+a=0,\quad\operatorname{Tr}_{\mathbf F_q/\mathbf F_2}(a)=1
\quad\text{表示 B7}.
\]
奇特征分别用 \(t^2=1\) 与 \(t^2=d\)，其中 \(d\) 非平方；因此没有把特征 2 的退化模型误作 split étale 块。

### 4.4 \(\operatorname{Aut}\times k^\times\) 贡献

零维 \(HH^4\) 只贡献零类；一维 \(HH^4\) 在 \(k^\times\) 下恰有零/非零两轨道。因此

| 块 | pair 轨道 | 非零 \(HH^4\) pair 轨道 | 贡献 |
|---|---:|---:|---:|
| B1 | 4 | 1 | **5** |
| B2 | 1 | 1 | **2** |
| B3 | 4 | 0 | **4** |
| B4 | 4 | 0 | **4** |
| B5 | 4 | 1 | **5** |
| B6 | 5 | 0 | **5** |
| B7 | 1 | 0 | **1** |

总贡献为 26。

## 5. 独立实现、扩域与命令

实现 A：CodexAIGC.finite_field_113.py 按四种共轭型求和，不枚举 \(q^{16}\) 个张量。

实现 B：CodexAIGC.verify_zero_block_direct.py 不 import A；对七个域枚举全部 \((g,c)\)，显式在本域消元 \(16\times16\) 矩阵。扩域模型为
\[
\mathbf F_4=\mathbf F_2[x]/(x^2+x+1),\quad
\mathbf F_8=\mathbf F_2[x]/(x^3+x+1),\quad
\mathbf F_9=\mathbf F_3[x]/(x^2+1).
\]

实现 C：CodexAIGC.verify_nonzero_blocks_hh4.py 独立重建 Smith 证书、characters、全部 algebra automorphisms、pair 轨道和 \(HH^4\) 秩；七个域都复得 \((5,2,4,4,5,5,1)\)。

~~~powershell
python .\CodexAIGC.finite_field_113.py --write
python .\CodexAIGC.verify_zero_block_direct.py --write
python .\CodexAIGC.verify_nonzero_blocks_hh4.py --write
python .\CodexAIGC.finite_field_113.py --manifest

python .\CodexAIGC.verify_zero_block_direct.py --check
python .\CodexAIGC.verify_nonzero_blocks_hh4.py --check
python .\CodexAIGC.finite_field_113.py --check
~~~

## 6. 证书边界

- 零块闭式适用于每个素数幂 \(q\)，不是数值猜测；逐元素程序冻结指定七域。
- B1--B5 的域无关性来自 unit Smith factors；B6--B7 来自有限可分性。
- 数值程序枚举作用群元素，但不枚举 \(q^{16}\) 个四张量。
- 完成的是 strict DG-isomorphism 分类计数；不声称其他 profile 或 quasi-isomorphism 分类。
