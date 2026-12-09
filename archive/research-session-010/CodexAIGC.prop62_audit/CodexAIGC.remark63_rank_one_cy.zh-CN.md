# Remark 6.3 的 `n=1` Calabi--Yau 严格审计

## 结论

令

`A=T_k(x)`, `|x|=1`, `d(x)=0`。

在 DG 代数的标准 graded-opposite、graded tensor product 及论文 Definition 6.1(4) 明写的**右** `A^e`-模约定下，

`RHom_{A^e}(A,A^e) ~= A`

于 `D((A^e)^op)` 中成立。因此该对象是 **0-Calabi--Yau DG algebra**；满足定义的整数唯一为 `N=0`。

结论在 `char(k)=2` 和 `char(k) != 2` 都成立。故 Remark 6.3 对单生成元平凡 DG free algebra 的“not Calabi--Yau”不仅未被 Proposition 6.4 推出，而且实际为假。

审计评级：重要性 5/5，相关度 5/5，置信度 5/5。

## 约定

设 `E=A^e=A tensor A^op`。标准 DG graded opposite 定义为

`a *_op b=(-1)^(|a||b|)ba`，

graded tensor product 采用 Koszul 符号。记

`L=x tensor 1`, `R=1 tensor x^op`。

二者次数均为 1；当 `char(k) !=2` 时

`RL=-LR`，

而 characteristic 2 时该式退化为 `RL=LR`。

`A` 的标准左 `E`-作用是

`(a tensor b^op).m=(-1)^(|b||m|)amb`。

Definition 6.1(4) 的右 `E`-模 `A` 采用对应的标准作用

`m.(a tensor b^op)=(-1)^(|b|(|m|+|a|))bma`。

特别地，

`x^j.L=x^(j+1)`, `x^j.R=(-1)^j x^(j+1)`，

所以 `1.L=1.R=x`。

## 显式半自由双模分解

取左 DG `E`-模

`F=E u direct_sum E v`,

其中 `|u|=|v|=0`，并定义

`d_F(u)=0`, `d_F(v)=(L-R)u`。

增广映射为

`epsilon(cu)=c.1 in A`, `epsilon(cv)=0`。

这是次数为 1 的 DG 微分，因为 `|L-R|=1`。对齐论文的 suspension 约定

`(Sigma^j W)^i=W^(i+j)`，

关系生成元 `x` 的次数 1 被一次 suspension 降到半基次数 0；这正是最后 CY 维数为 0、而不是普通未分次代数计算中的 1 的原因。

### 精确性

`E` 有 PBW 基

`{L^p R^q | p,q>=0}`。

在总次数 `m`，`dim E^m=m+1`。右乘 `r=L-R` 给出

`L^p R^q r=(-1)^q L^(p+1)R^q-L^pR^(q+1)`。

这些列构成秩 `m` 的阶梯矩阵，所以 `c |-> cr` 在每一次数单射。由于 `r.1=0`，像包含于 `epsilon:E^m->A^m` 的核；后者满射且核维数为 `m`，故二者相等。于是 `F->A` 是拟同构，且 `F` 有两个零次半基，是有限 semi-free resolution。

链图可写为

```text
F = E u  direct_sum  E v
        d(u)=0
        d(v)=(L-R)u

degree m-1:  E^(m-1) v
                  |  c v |-> (-1)^(m-1)c(L-R)u
                  v
degree m:      E^m u  --epsilon-->  A^m
```

## 对偶复形

令 `u*,v*` 为 `Hom_E(F,E)` 的右 `E`-自由半基。按论文使用的 Hom 微分

`d_Hom(f)=d_E f-(-1)^|f| f d_F`，

直接代入得到

`d_Hom(u*)=-v*(L-R)`, `d_Hom(v*)=0`。

因此

`H(Hom_E(F,E)) = v* [E/(L-R)E]`

作为右 `E`-模成立。这里出现的是**右理想** `(L-R)E`；它与分解一侧的左理想 `E(L-R)` 不应混淆。

## 与右 `E`-模 `A` 的显式同构

定义

`theta:E/(L-R)E -> A`,

`theta([c])=1.c`。

因为 `1.(L-R)=0`，映射良定义且右 `E`-线性。它由 `[1] |->1` 给出满射。左乘 `L-R` 在每个正次数秩为 `m`，所以商的每一分次维数为 1，与 `A^m=kx^m` 相同；故 `theta` 是同构。

在 PBW 元上可写成

`theta([L^pR^q])=(-1)^(pq+q(q-1)/2)x^(p+q)`。

这个公式逐项满足 `theta([cL])=theta([c]).L` 和 `theta([cR])=theta([c]).R`。

于是

`RHom_E(A,E) ~= Hom_E(F,E) ~= A`

于右 `E`-模导出范畴中成立。

## suspension 与整数 `N`

论文约定 `(Sigma^jA)^i=A^(i+j)`。上面的 RHom 与 `A` 都从次数 0 开始，并且每个非负次数都有一维上同调。若

`RHom_E(A,E) ~= Sigma^(-N)A`，

比较最低非零上同调次数即得 `N=0`。所以它严格是 0-Calabi--Yau，不可能同时是非零维数的 Calabi--Yau。

## characteristic 2 与非 2

| 情形 | `E` 中关系 | 有效分解关系 | 对偶商 | 结论 |
|---|---|---|---|---|
| `char(k)!=2` | `RL=-LR` | `L-R` | `E/(L-R)E` | 无 twist，`~=A`，0-CY |
| `char(k)=2` | `RL=LR` | `L-R=L+R` | `E/(L+R)E` | 符号退化但仍 `~=A`，0-CY |

原论文全局假设是代数闭特征零域，故其实际范围属于第一行。

## ordinary opposite、错误的正号与 Nakayama twist

1. 对一般 DG 代数，普通 opposite `a*_un b=ba` 不带 Koszul 符号，不能与原微分及 graded tensor product 自动组成标准 DG enveloping algebra。Definition 6.1 中的 `A^e` 应按 graded opposite 理解。
2. 本例恰有 `d=0`。若把**所有** Koszul 符号都丢掉，另行构造普通未分次式 enveloping algebra，则 `L,R` 交换，同样由 `L-R` 得到普通商 `E/(L-R)`，结论仍是无 twist 的 `A`。但这是另一模范畴，不能充当标准 DG 计算的证明。
3. characteristic 非 2 时，一个常见误算是把分解写成 `d(v)=(L+R)u`。它不可能分解 `A`，因为

   `(L+R).1=2x !=0`。

   若仍形式地对偶，会得到关系 `[L]=-[R]`，并看见 `x |-> -x` 的 Nakayama 型 twist；这个 twist 是错误正号制造的伪影。characteristic 2 时正负号相同，所以该错误会被掩盖。

## 论文记号缺口

论文没有显式定义 graded opposite 或右 `A^e`-作用；Definition 6.1(4) 写的是 `D((A^e)^op)`，Proposition 6.4 的证明却一度写成 `D(A^e)`。本报告按 Definition 6.1(4) 的类型和标准 DG 约定完成计算。即使把后者视为排印错误，显式右模同构已消除了侧别歧义。

## 论文自身给出的外部交叉校准

该文引言第 2 页已经引用 Mao--Gao--Yang--Chen 的结论：零微分 DG polynomial algebra 在生成元个数为奇数时 Calabi--Yau。单生成元时

`k<x>=k[x]`

（只有一个字母，交换与非交换单词没有区别），所以本对象同时是他们所称的单生成元 DG polynomial algebra。该被引结果也判定它 Calabi--Yau，与 Remark 6.3 的泛化直接冲突；本报告的双模计算进一步确定了其 DG Calabi--Yau 维数为 0。官方来源：<https://arxiv.org/abs/1711.01156>。

## 机器核验

`CodexAIGC.verify_rank_one_cy.py` 在 PBW 基上分别于有理数和 `F_2` 中核验：

- 分解微分每个次数的秩；
- 增广杀死分解微分的像；
- Hom 对偶微分每个次数的秩；
- `theta` 杀死右理想并与 `L,R` 右作用相容；
- characteristic 非 2 时错误的 `L+R` 在 `1` 上取值 `2x`。

默认检查到总次数 8。
