# Drensky--Yu `math/0606517v1` 逐页凝练

目标论文：Vesselin Drensky、Jie-Tai Yu，*Cancellation conjecture for free associative algebras*，arXiv:math/0606517v1（2006-06-21；后发表于 *Proceedings of the AMS* 136 (2008), 3391--3394）。PDF SHA256：`46F264F446B7C0E7CD681EE446A15A198F7B9E504D12AA5B63F0FA6FF0113F98`。

## 第 1 页

论文提出非交换自由积版本的 Zariski cancellation：若任意含幺 \(K\)-代数 \(R\) 满足

\[
R *_K K[z]\cong K\langle x_1,\ldots,x_n\rangle,
\]

是否必有 \(R\cong K\langle x_1,\ldots,x_{n-1}\rangle\)。作者宣布并在后文证明 \(n=2\) 的任意域情形，同时回顾交换多项式环的经典 cancellation。

## 第 2 页

Theorem 1.3 精确陈述 rank-two 结论。作者先写出 \(R*K[z]\) 的交替词基，并记录 \(K\langle x_1,\ldots,x_n\rangle\cong K[x_1]*\cdots*K[x_n]\)。证明工具是自由结合代数中的代数相关性：两元素相关当且仅当交换子为零，以及 Bergman centralizer theorem \(C(f)=K[u]\)。这些工具针对无 differential 的含幺代数。

## 第 3 页

主证明先由商掉理想 \((z)\) 看出 \(R\) 至多二生成。若两个生成元自由，则再自由积一个 \(K[z]\) 会得到 rank three 自由代数，与 rank two 假设矛盾；因此 \(R\) 的元素落入某个一变量中心化子 \(K[u]\)。把 \(u=u_0+u_1\) 按 \(z\)-次数零/正分开，再令 \(z=0\)，得到 \(R\subseteq K[u_0]\subseteq R\)，故 \(R=K[u_0]\cong K[x]\)。同页以 Jacobian 版本给出交换 rank-two cancellation 的短证明。

## 第 4 页

参考文献定位了两个直接工具源：Bergman 的自由结合代数 centralizer theorem 与 Cohn 的 *Free Rings and Their Relations*。论文没有处理 DG 结构、保持内部权重的三角同构、或一般因子 \(A*_kC\cong B*_kC\) 的消去；因此它是本项目 Q002 的相邻先例，而不是 weighted DG cancellation 的现成证明。

## 与本项目的精确关系

- 可用：说明即使忘掉 differential，任意未知代数因子的自由积 cancellation 在文献中也是非平凡问题；rank two 可由中心化子方法解决。
- 不可直接用：本项目中的每个底层代数已经是某个 tensor algebra，困难在于 differential 是否保留自由因子，以及 nonlinear triangular automorphism 是否混合因子。
- 潜在线索：若某个 weighted DG 稳定化问题能把公共因子压缩成一个 degree-isolated cycle generator，Bergman centralizer/代数相关方法也许能控制底层嵌入；这目前只是研究方向，不是已证结论。
