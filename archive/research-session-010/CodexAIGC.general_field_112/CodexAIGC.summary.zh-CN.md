# 一般域 \((1,1,2)\) 阶段摘要

**已证明。** 对任意域 \(k\)，权重 \((1,1,2)\) 的一般微分为
\(d(u)=q(u)+\ell(u)z\)、\(d(z)=\tau+Lz+zR\)，共有 22 个系数；
带符号的 \(d^2=0\) 可压缩为 8 组坐标无关张量方程，对应
\(12+12+29=53\) 个自由词系数槽。完整分次自同构是
\(u\mapsto Pu,z\mapsto\gamma z+h\)，其中
\(P\in GL_2(k),\gamma\in k^\times,h\in U^{\otimes2}\)。非极小层
\(\ell\ne0\) 在每个域上恰有两个同构类：
\(dv=z,dz=0,dw=0\) 与 \(dv=z,dz=0,dw=w^2\)。中间正规形
\(dw=\lambda w^2\) 在 \(W=\mu w\) 下满足
\(\lambda\mapsto\lambda/\mu\)，故所有 \(\lambda\ne0\) 显式归一到 1；
零/非零两类由 \(\dim H^1=1/0\) 区分。因此 \(\mathbb F_2\) 的两类在一般
域上既不合并也不分裂。

**极小层的结构框架已证明，但逐域显式表仍 open。** 正确的统一记号是
\[
dz=\tau+\chi_Lz-z\chi_R.
\]
此时 \(B=U^*\) 是二维结合非幺代数，\(\chi_L,\chi_R\) 是有序乘法
characters，且
\([\tau]\in HH^3_{\mathrm{nu}}(B,{}_{\chi_L}k_{\chi_R})\)。这里
\(HH^\bullet_{\mathrm{nu}}\) 固定表示
\(C^n_{\mathrm{nu}}=\operatorname{Hom}(B^{\otimes n},M)\) 的上同调；
它逐链等同于外部 unitization \(B^+=k1\oplus B\) 的 normalized
Hochschild 复形，并可无歧义写成
\[
HH^n_{\mathrm{nu}}(B,M)
\cong\operatorname{Ext}^n_{(B^+)^e}(B^+,M),
\]
而不是含混的非幺 \(\operatorname{Ext}_{B^e}\)。若
\(q'=P^{\otimes2}qP^{-1}\)，则
\(\alpha=P^\vee:B_{q'}\to B_q\) 且
\([\tau']=\gamma^{-1}\alpha^*[\tau]\)；固定 \(B\) 时令
\(g=(P^{-1})^\vee\)，即
\([\tau]\mapsto[\gamma^{-1}\tau\circ(g^{-1})^{\otimes3}]\)。
二次平移再加上 \(\delta h\)，所以 \([\tau]\) 还要除以
\(k^\times\)。若原式写成
\(dz=\tau+Lz+zR\)，一般特征下必须取
\(\chi_L=L,\chi_R=-R\)；仅在特征二时负号消失。下一步仍需按具体域列出
二维代数 forms、characters、\(HH^3_{\mathrm{nu}}\) 与射影自同构轨道，本文没有声称已经
完成这张一般域轨道表。

**机器复核。** 随附 SymPy 程序在整数多项式环上直接展开带符号 Leibniz
规则，逐词核对 53 个槽、特征二无符号专化、Hochschild \(\delta_2/\delta_3\)
与 rank-one 消元；当前结果为 `PASS`。
