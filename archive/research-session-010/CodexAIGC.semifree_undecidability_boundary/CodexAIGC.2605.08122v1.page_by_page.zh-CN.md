# Manolescu–Rozenblyum 2605.08122v1 逐页摘要

论文：Ciprian Manolescu、Nick Rozenblyum，*Undecidability problems for semifree DG algebras*，arXiv:2605.08122v1，2026-04-28，共 6 页。

## 第 1 页

文章提出主定理：在任意非零、含幺、Turing 可计算的交换底环上，有限生成 semifree 非交换 DGA 的 stable tame isomorphism、quasi-isomorphism 与 derived Morita equivalence 三个判定问题均不可判定。作者给出两条归约路线，分别从有限表示结合代数的零代数问题和有限表示群的平凡群问题出发。需要注意，本文采用同调分次，微分次数为 \(-1\)，并允许次数 \(0\) 生成元。

## 第 2 页

本页给出 semifree、elementary/tame automorphism、stabilization、stable tame isomorphism、quasi-isomorphism 与 derived Morita equivalence 的精确定义。稳定化加入一对次数 \(k+1,k\) 的生成元 \(e,f\)，满足 \(\partial e=f,\partial f=0\)。随后引用 Bokut’ 的不可判定性：无法判定有限表示非交换含幺结合代数是否为零代数。

## 第 3 页

第一条归约把有限关系 \(f_j\in R\langle x_1,\ldots,x_n\rangle\) 编码为 DGA \(A\)：\(x_i\) 次数 \(0\)、\(\partial x_i=0\)，\(r_j\) 次数 \(1\)、\(\partial r_j=f_j\)，所以 \(H_0(A)\) 是给定商代数。比较对象 \(B\) 取同样生成元但令 \(\partial r_j=1\)，故 \(B\) acyclic。命题 3 证明 stable tame、quasi-isomorphism、derived Morita equivalence 与原商代数为零等价。这里次数 \(0\) 生成元和常数边界 \(1\) 都是归约的核心。

## 第 4 页

第二条归约从有限表示群 \(G\) 出发。用形式逆元和关系多项式构造两个 DGA：二者都有次数 \(0\) 的群生成元 \(X\)，以及次数 \(1\) 的关系生成元 \(Y\) 与附加生成元 \(Z\)。在 \(A\) 中 \(\partial z_x=0\)，在 \(B\) 中 \(\partial z_x=x-1\)。于是 \(H_0(A)\cong R[G]\)，而 \(H_0(B)\cong R\)。

## 第 5 页

若 \(A,B\) derived Morita equivalent，则 Hochschild 同调不变；\(HH_0(R[G])\) 是以 \(G\) 的共轭类为基的自由 \(R\)-模，而 \(HH_0(R)\cong R\)，因此 \(G\) 只能有一个共轭类，即 \(G=1\)。反向若 \(G=1\)，每个 \(x-1\) 可写为关系的双边组合；把相应次数 \(1\) 元素加到 \(z_x\) 上得到 tame DGA isomorphism。此证明还推出 tame isomorphism 本身不可判定，并适用于带自然 augmentation 的版本。

## 第 6 页

参考文献把证明连接到 Adyan–Rabin、Bokut’、Dimitroglou Rizell 的 acyclic stable-tame 结果、Keller 的 DG Morita/Hochschild 不变性，以及 Legendrian contact DGA 文献。对本项目最重要的引用是 Dimitroglou Rizell 2017：当出现边界为 \(1\) 的生成元时，acyclic semifree DGA 的 stable-tame 类型高度塌缩。

## 本项目适用性结论

本文的不可判定性定理不能直接套到 connected、有限正权重、上同调次数 \(+1\) 的 DG 自由代数分类：两条归约都依赖次数 \(0\) 生成元，第一条还显式依赖常数边界 \(1\)，第二条依赖 \(\partial z=x-1\)。它证明的是 tame/stable tame、quasi-isomorphism 和 derived Morita 的不可判定性，也没有单独证明本项目所研究的 strict graded DG isomorphism 不可判定。

