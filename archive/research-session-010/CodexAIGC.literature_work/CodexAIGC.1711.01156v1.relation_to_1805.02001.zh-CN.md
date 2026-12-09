# arXiv:1711.01156v1 与 arXiv:1805.02001v1 的精确关系

## 1. 明示引用在哪里

arXiv:1805.02001v1 对本篇的引用标签是 `[MGYC]`：

1. PDF 物理第 1 页的引言表格把 `[MGYC]` 对应到底层 graded algebra 为 “polynomial algebra” 的 DG 研究。
2. PDF 物理第 2 页明确转述：degree-one DG polynomial algebras 已在 `[MGYC]` 中系统研究，并称非平凡例全部 Calabi–Yau、零微分例恰在生成元个数为奇数时 Calabi–Yau。
3. PDF 物理第 29 页参考文献给出 `[MGYC]` 的作者、题名与 DOI `10.1007/s11425-017-9182-1`。

因此是**明确的文献引用**，不是仅凭作者重合推断。需要同时澄清：1805.02001 的 Remark 6.3 附近没有再次标 `[MGYC]`；下述矛盾是把同一篇论文第 2 页的引用与第 24 页的普遍命题放在共同的 rank-one 对象上比较所得。

官方记录：

- [arXiv:1711.01156v1](https://arxiv.org/abs/1711.01156v1)
- [arXiv:1805.02001v1](https://arxiv.org/abs/1805.02001v1)

## 2. 两篇论文的对象何时重合

通常两篇论文研究不同底层代数：

```text
1711.01156: k[x_1,...,x_n]       （普通交换多项式代数）
1805.02001: k<x_1,...,x_n>       （自由结合/张量代数）
```

当且仅当生成元数 `n=1` 时，任意单词都是 `x^q`，所以

```text
k<x> = k[x]
```

作为带 `|x|=1` 的 graded associative algebra 完全相同。两篇论文也采用相同的 cochain Leibniz 规则、graded opposite 与 CY 双模定义。因此 rank-one 零微分对象

```text
A=(k<x>,d=0)=(k[x],d=0), |x|=1
```

是可以逐字比较的共同测试例，而不是类比。

## 3. 直接矛盾

| 来源 | 位置 | 对共同 rank-one 对象的结论 |
|---|---|---|
| arXiv:1711.01156v1 | PDF 第 16–19 页 Theorem 6.4；第 19 页 Corollary 6.5 | 一生成元为奇数，故 `A` Koszul、homologically smooth、Gorenstein，并且 0-Calabi–Yau。 |
| arXiv:1805.02001v1 | PDF 第 24 页 Proposition 6.2 | 对所有 `n` 声称 trivial DG free algebra 不 Gorenstein。 |
| arXiv:1805.02001v1 | PDF 第 24 页 Remark 6.3 | 由前述命题声称 trivial DG free algebra 不是 Calabi–Yau。 |

所以在 `n=1`：

```text
1711.01156 Corollary 6.5: Gorenstein + 0-CY
1805.02001 Proposition 6.2 / Remark 6.3: non-Gorenstein + non-CY
```

二者不可同时成立。现有独立的全次数 `RHom` 与半自由双模计算支持 1711.01156 在这个 rank-one 边界的结论：`RHom_{A^e}(A,A^e)\simeq A`，故 0-CY；1805.02001 的 Proposition 6.2 在 `n=1` 漏判了 Hom 复形的次数/边界，Remark 6.3 随之失败。该独立计算已在本语料库针对 1805.02001 的专项审计中记录，本文件不重复修改其产物。

## 4. 引用并不替 1711.01156 的全部结论背书

1805.02001 第 2 页转述 `[MGYC]` “所有非平凡 DG polynomial algebra 都 Calabi–Yau”。本次全文审计表明，这一被转述的普遍命题本身在 `n\ge3` 不成立：1711.01156 的 Proposition 5.1 把

```text
k[x_2,...,x_n]^(2)
```

误认为由全部二次单项式自由生成的多项式环，导致 Corollary 6.3 错套 Theorem 6.2。对 `n\ge3`，该 Veronese 环在锥顶奇异，非平凡 DG algebra 虽 formal 却不 homologically smooth，因而按两篇论文共同采用的定义不可能 Calabi–Yau。

于是两层判断必须分开：

- `[原文引用事实]` 1805.02001 的确引用并正面转述 1711.01156。
- `[独立核验]` 1711.01156 的 rank-one 零微分奇偶结论正确，能反驳 1805.02001 Remark 6.3。
- `[独立核验]` 1711.01156 的 `n\ge3` 非平凡普遍 CY 结论又被自身的 Veronese 错误破坏；不能用它反过来作为高秩 free algebra 的可靠类比。

## 5. 逻辑依赖而非主题相似

1711.01156 的 Theorems 3.1/4.1 并不是 1805.02001 的 crisscross 分类定理的证明前提：前者利用交换关系把微分压缩为一个线性式 `L`，后者允许一般自由代数二次微分并以矩阵结合律方程描述。精确关系是：

1. 文献史/动机上，1805.02001 明示以 `[MGYC]` 作为 polynomial-body 的前例；
2. 对象上，commutative 例是 free 例加交换关系后的特殊商，但一般同构分类并非直接继承；
3. 结论校准上，rank-one 两类完全重合，产生决定性的反例；
4. 高秩同调性质上，1711.01156 的错误不能作为 1805.02001 的支持证据。
