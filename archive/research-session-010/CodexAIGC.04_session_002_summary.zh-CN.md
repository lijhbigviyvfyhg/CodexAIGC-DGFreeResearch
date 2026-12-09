# Session 002 综合研究摘要

日期：2026-08-26  
状态：第二个可复核检查点；长程分类任务继续开放。

## 一、本 session 的新增主结果

### 1. 任意有限 weighted profile 的统一轨道定理

若 `V=direct-sum V_n` 只有有限多个非零有限维分量，`A=T(V)`，则次数
`+1` derivation 的参数维数、minimal 候选维数、`d^2=0` 的自然自由词槽数
和有限域上完整三角自同构群阶都有闭式公式。严格 DG 同构类精确等于

`square-zero quadratic locus / full triangular graded automorphism group`。

这给出任意有限 profile、任意有限域上必然终止的分类算法；它没有把一般轨道
商误称为某种已知普通三维代数列表，也不自动推出 weighted
Krull--Schmidt/cancellation。算术回归精确恢复：

- `(1,1,2)`：22 个参数、53 个自然槽、`F_2` 自同构群阶 96；
- `(1,2,2)`：13 个参数、27 个自然槽、`F_2` 自同构群阶 24。

证明与验证器位于 `CodexAIGC.weighted_general_framework/`。

### 2. `F_5` 上 `(1,1,2)` 的完整严格分类

精确结果为：

| 层 | square-zero 参数点 | 严格 DG 同构类 |
|---|---:|---:|
| minimal | 732,025 | 903 |
| nonminimal | 75,000 | 2 |
| 总计 | 807,025 | 905 |

`5^8=390,625` 个 based 二维乘法中有 793 个结合乘法，形成 8 个
`GL_2(F_5)` 块；minimal 块贡献为
`877,5,2,4,4,5,5,1`。全部 732,025 个合法 minimal 点在完整群生成元下的
直接轨道闭包得到同样的 903 类，并与非幺 bar `HH^3` 代表逐轨道匹配。零乘法
块另有独立 Burnside 核验 `1,683,840/1,920=877`。冻结包位于
`CodexAIGC.f5_minimal_classification/`。

### 3. Proposition 6.2 与 Remark 6.3 的严格边界修正

在原 Proposition 6.2 假设下，对 `n>=1` 的完整计算给出

\[
\dim H^0RHom_A(k,A)=n,
\qquad
\dim H^mRHom_A(k,A)=n^{m-1}(n^2-1)\quad(m\geq1).
\]

所以 Koszul 与 homologically smooth 结论保留；Gorenstein 在 `n=1`
成立，只在 `n>=2` 失败；若允许零生成元，`n=0` 的退化情形另行等同于
`A` 拟同构于 `k`，也为 Gorenstein。特别地，`T_k(x), |x|=1,d=0` 是最小
正秩反例。

更强地，按标准 graded-opposite 约定的显式双模分解在右 `A^e`-模导出范畴中给出

\[
RHom_{A^e}(A,A^e)\simeq A,
\]

故此 rank-one 例是 0-Calabi--Yau，Remark 6.3 在 rank one 为假。该结果由
有理数与 `F_2` 上的 PBW 矩阵/右线性检查支持，并与目标论文自己引用的
arXiv:1711.01156v1 Theorem 6.4/Corollary 6.5 一致。完整审计在
`CodexAIGC.prop62_audit/`；外部论文目前只做了定向阅读，不冒充全文审计。

### 4. 第三个 Lean4 证书

`CodexAIGC.RankOneNormalization.lean` 在 `F_2^2` 上验证：非零线性泛函存在
适配基；`z'=z+q(v)` 是可逆（事实上为 involution）的 degree-two 坐标变化；
新坐标下 `d(v)=z'`、`d(z')=0`，且 `d(w)` 无 `z'` 分量；保持线性泛函的
自同构固定唯一非零 kernel 向量。它补上此前 rank-one 系数证书假设的归一化
入口。三个 Lean 文件均以 Lean 4.31.0 编译，无 Mathlib、`sorry`、`admit` 或
新增公理。尚未形式化的是完整 tensor-basis 共轭与环境 DG 代数同构包装。

### 5. coproduct 的下一批有限窗口

七个新 `F_2` target profiles 的 `(square-zero, orbits, decomposable)` 为：

```text
(1,3):       (8,   6,  2)
(2,3):       (3,   3,  1)
(2,2,3):     (19,  7,  3)
(2,3,3):     (7,   3,  3)
(1,3,3):     (116, 17,  6)
(1,2,3):     (168, 45, 15)
(2,3,3,3):   (15,  3,  3)
```

每个窗口的递归原子多重集歧义均为 0；57 个固定公共因子稳定化映射没有发现
cancellation 反例。两套独立实现均通过。此处只报告有限窗口事实，不外推一般
weighted 消去定理。冻结包位于 `CodexAIGC.f2_next_coproduct_search/`。

## 二、当前统一图景

标准全 degree-one 层对偶于有限维结合、一般非交换、非幺代数，并由有限维
代数的不可分解理想唯一分解得到自由交换 coproduct 幺半群、Krull--Schmidt
和 cancellation。一般 weighted 层则统一为二次零点集除以三角群；minimal
`(1,1,2)` 层进一步压缩成二维结合非幺代数、两个有序 characters 与实际
非幺 bar `HH^3` 类。两种层次已经分清，不能把标准层的普通代数定理无条件
外推到 weighted 层。

## 三、验证边界与下一步

- 已证明：一般 finite-profile 严格轨道归约；任意域 rank-one 两正规形；
  Proposition 6.2 边界修正；rank-one 0-Calabi--Yau。
- 已穷举核验：`F_2/F_3/F_5` 的 `(1,1,2)` 表，以及列出的 coproduct 窗口。
- 尚开放：`F_7` 与无限/非闭域显式轨道；一般 weighted cancellation；一般
  profile 的短 higher-algebra normal forms；完整 53-slot Lean 定理；
  arXiv:1711.01156v1 的全文逐页审计。

下一 session 优先考虑 `F_7` 的结构化枚举、寻找真正的 weighted cancellation
反例、将两个 rank-one Lean 文件包装成环境 tensor-DG 定理，以及继续目标论文
其余 source-level 依赖链审计。
