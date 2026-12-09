# Proposition 6.2 小维边界严格审计

## 结论

**Proposition 6.2 的“非 Gorenstein”部分在 `n=1` 明确为假；若允许零个自由生成元，则在 `n=0` 也为假。** 这不是单纯的证明省略，而有最小显式反例。原命题的 Koszul 与 homologically smooth 部分在这些边界仍成立。

更精确的可证修正版是：在原命题假设下，按该文 Definition 6.1 的定义，

1. `A` 对所有 `n>=0` 都是 Koszul 且 homologically smooth；
2. `A` 在 `n=0,1` 时是 Gorenstein；
3. `A` 在 `n>=2` 时不是 Gorenstein。

如果作者约定 `n` 必须为正整数，只需删去 `n=0`，而 `n=1` 反例完全不受影响。

审计评级：**重要性 5/5，相关度 5/5，置信度 5/5。**

## 定义与记号

- `T_k(V)` 表示向量空间 `V` 上的自由结合张量代数，不施加交换关系。
- connected cochain DG algebra 指负次数为零且 `A^0=k` 的上链 DG 代数。
- semi-free resolution 是底层分次模由逐层附加自由半基得到的 DG 模分解；本题的半基全在次数零。
- 本报告严格采用原文 Definition 6.1：若总上同调向量空间 `H(RHom_A(k,A))` 的 `k`-维数等于 1，则称 `A` Gorenstein。

令 `V=k{x_1,...,x_n}`，并把

`B=T_k(V), d_B=0`。

原假设给出一次闭元 `y_i in A^1`，且它们的类自由生成 `H(A)`。因此映射

`phi:B -> A, x_i |-> y_i`

是 DG 代数拟同构。

## 原证明真正证明了什么

作者的有限半自由分解可写成

`F_A = A e_0 direct_sum (direct_sum_i A e_i)`,

其中所有 `e_i` 都在次数零，`d(e_0)=0`、`d(e_i)=y_i e_0`，并有 `F_A -> k`。这足以得到：

- 半基集中在次数零，因此是 Koszul；
- 半基有限，因此 `k` 是 compact；按论文引用的等价条件，`A` homologically smooth。

问题只发生在最后一步。作者得到

`H^0 Hom_A(F_A,A) = direct_sum_{i=1}^n k e_i*`

后直接推出非 Gorenstein。这个推论仅在 `n>=2` 时成立；`n=1` 时右端恰好一维，正好满足 Definition 6.1 的数值，而不是反驳它。

## 全次数 RHom 计算

### 1. 约化到零微分自由代数

令 `F_B` 是把上式中的 `A,y_i` 换成 `B,x_i` 得到的分解，并令

`C_A=Hom_A(F_A,A)`, `C_B=Hom_B(F_B,B)`。

映射 `phi` 在各系数分量上给出链映射 `C_B -> C_A`。子复形

`E_A=direct_sum_i e_i* A subset C_A`

及商复形 `C_A/E_A ~= e_0* A` 给出短正合列；对 `B` 也一样。子复形上的映射是 `n` 份 `phi` 的直和，商上的映射是一份 `phi`。它们都是拟同构，所以短正合列的同调长正合列给出

`C_B -> C_A`

也是拟同构。因此只需计算 `C_B`。

### 2. 单词基上的微分

采用原文右系数记号，有

`C_B = e_0* B direct_sum (direct_sum_i e_i* B)`，

并且（整体符号不影响下述结论）

`delta(e_0* w) = - sum_i e_i* (x_i w)`,

`delta(e_i* w)=0`。

这里 `w` 遍历自由单词。不同 `w` 对应的像具有互不相交的单词支撑，所以当 `n>=1` 时，`delta:e_0*B^m -> direct_sum_i e_i*B^(m+1)` 是单射，秩为 `n^m`。

于是

`dim H^0(C_B)=n`，

且对 `m>=1`，

`dim H^m(C_B)=n*n^m-n^(m-1)=n^(m-1)(n^2-1)`。

这给出完整判定：

- `n=1`：`H^0 ~= k`，所有 `H^m (m>=1)` 为零，总维数为 1；
- `n>=2`：仅 `H^0` 已有维数 `n>1`，而且更高次数通常也非零；
- `n=0`：复形退化为 `Hom_A(A,A)`，在 `H(A)=k` 的假设下总上同调为 `k`。

## 最小显式反例

取

`A=T_k(x)=k<x>, |x|=1, d(x)=0`。

则 `H(A)=k<[x]>`，完全满足 Proposition 6.2 的 `n=1` 假设。分解为

`F=Ae_0 direct_sum Ae_1`, `d(e_1)=x e_0`。

对每个 `m>=0`，

`delta(e_0* x^m)=-e_1* x^(m+1)`, `delta(e_1* x^m)=0`。

因此 `e_1*` 给出唯一的非零上同调类，而每个 `e_1*x^m (m>=1)` 都是边界。故

`H(RHom_A(k,A)) ~= k`

且 `A` 按原文定义是 Gorenstein。这直接反驳原结论。

若允许 `n=0`，更小的反例是 `A=k`：显然 `RHom_k(k,k)=k`。

## 错误类型分层

| 项目 | 判定 | 证据 |
|---|---|---|
| Proposition 6.2 的非 Gorenstein 结论（`n=1`） | **已证伪** | 上述显式复形在全部次数的上同调恰为 `k`。 |
| Proposition 6.2 的非 Gorenstein 证明 | **逻辑越界** | 从 `dim H^0=n` 推出总维数不为 1，必须有 `n>=2`。 |
| `n=0` | **条件性反例** | 原文没有明写 `n>=1`，但作者可能把自然数默认为正；无论如何不影响 `n=1`。 |
| Koszul 结论 | **可保留** | 所构造半基有限且集中在次数零。 |
| homologically smooth 结论 | **可保留（沿用原文引用的 compact 等价）** | 同一有限半自由分解使 `k` compact。 |
| Remark 6.3 “任意平凡 DG free algebra 非 Gorenstein” | **已证伪** | `T_k(x),d=0`。 |
| Remark 6.3 对 `n=1` 的非 Calabi--Yau 推断 | **已由后续直接计算证伪** | Proposition 6.4 只有 `CY => Gorenstein`，不能反向使用；独立双模计算进一步给出 `T_k(x),d=0` 是 0-Calabi--Yau。详见 `CodexAIGC.remark63_rank_one_cy.zh-CN.md`。 |
| Remark 6.3 的 `Theorem 6.2` | **排印/引用类型错误** | 标签实际属于 Proposition 6.2。 |

## 对全文依赖的影响

1. 引言第 2 页“任意平凡 DG free algebra 非 Gorenstein”必须改成至少“有 `n>=2` 个生成元的平凡 DG free algebra”。
2. Remark 6.3 同样必须改；其对 `n=1`（以及若允许时的 `n=0`）排除 Calabi--Yau 的理由失效。
3. Theorem 6.6 固定 `n=2`。因此仅就 Proposition 6.2 的这个边界错误而言，零微分二生成元确实落在 `n>=2` 的有效范围；Theorem 6.6 不因本错误单独倒塌，但仍需结合第 4--5 节的独立错误重新审计。

## 机器校验

`CodexAIGC.verify_prop62_boundary.py` 在单词基上构造 `C^m -> C^(m+1)` 的实际矩阵，并在 `F_2` 上做高斯消元。矩阵的非零列支撑两两不交且系数都是单位 `+/-1`，所以秩与域无关。默认核验 `0<=n<=4`、`0<=m<=5`，并逐项断言上面的闭公式和 `delta^2=0`。

运行：

```powershell
python .\CodexAIGC.verify_prop62_boundary.py --max-n 4 --max-degree 5
```

本审计不修改主 `papers.json`、README、ledger、数据库或主定理文档。
