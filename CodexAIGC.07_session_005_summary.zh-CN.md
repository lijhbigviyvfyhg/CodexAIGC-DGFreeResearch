# Session 005：任意域 \((1,1,2)\) 结构分类与 coproduct 边界

本 session 把上一阶段只覆盖稠密开层的无限域研究推进到整个
\((1,1,2)\) 型的结构分解。设
\(\mathcal Z(k)\) 为零乘法块
\(\tau\in(k^2)^{\otimes3}\) 在严格 DG 同构下的轨道集，设
\(\operatorname{QExt}_2(k)\) 为二次域扩张的 \(k\)-同构类集合。
现在得到

\[
\boxed{
\begin{aligned}
\#\operatorname{Iso}_{(1,1,2)}(k)
 &=\#\mathcal Z(k)+27+\#\operatorname{QExt}_2(k),\\
\#\operatorname{Decomp}_{(1,1,2)}(k)
 &=17+\#\operatorname{QExt}_2(k),\\
\#\operatorname{Indecomp}_{(1,1,2)}(k)
 &=\#\mathcal Z(k)+10.
\end{aligned}}
\]

这些等式是严格 \(k\)-有理轨道的集合/基数分层，不把群概形的
非约化方向偷换成 \(k\)-点，也不声称整个 weighted coproduct
幺半群已经满足 cancellation 或 Krull--Schmidt。

## 本次冻结的五个结果

1. **特征不为三的 rank-one 零块完成。**  固定行方向后的抛物群
   作用给出 \(E\ne0\) 上的不变量
   \(I,K,J=K^2E\)。\(K=0\) 的有理轨道由
   \((I,[E])\in k\times k^\times/(k^\times)^2\) 参数化。
   \(E=0\) 在奇特征由 \(H=AC-\frac34B^2\) 参数化；在特征二由
   \((B,[D])\in k\times k/\{u^2+Bu\}\) 参数化。特征二中
   \(K=0\) 闭包必须先对 \(E\) 饱和，正确方程是 \(AE+BC=0\)。

2. **特征三的 rank-one 零块完成。**  不使用 \(1/3\) 的八坐标
   切片给出作用
   \(A'=b^{-1}(A-da+a^3E)\)。唯一特殊行方向 \(d=0\) 上，每个
   \(B\) 分成 \(A=0\) 与 \(A\ne0\) 两轨。若 \(q=3^m\)，rank-one
   轨道数为 \(q(q+2)^2\)；完整 \(\mathbf F_3\) 与独立
   \(\mathbf F_9\) 计算一致。

3. **rank-zero 的 cubic-algebra 变体。**  \(W_\tau=0\) 的空间是
   \(\Gamma^3(k^2)\)。当 \(\operatorname{char}k\ne3\) 时，
   \(\Gamma^3\to\operatorname{Sym}^3\) 是等变同构，原
   \(\operatorname{GL}_2\times\mathbb G_m\) 作用等价于 twisted
   \(\operatorname{GL}_2\) 作用；Delone--Faddeev 因而把轨道精确
   对应到三维交换含幺 \(k\)-代数。perfect 特征三则有
   \(4+\lvert k^\times/(k^\times)^2\rvert\) 个 divided-cubic 轨道。
   imperfect 特征三的统一显式参数表仍开放。

4. **所有非零 minimal 块完成为 strict \(k\)-rational 分类。**
   六个固定二维结合非幺代数块贡献
   \(5,2,4,4,5,5\)，每个二次域扩张再贡献一个块，所以总数是
   \(25+\#\operatorname{QExt}_2(k)\)。其中
   \(13+\#\operatorname{QExt}_2(k)\) 可分，恰有 12 类不可分。
   特征二的 B5 与纯不可分 B7 有非平凡无穷小自同构，因此本结果
   明确只声称 \(k\)-点轨道与 \(H_B(k)\)-稳定子，不声称完整商栈。

5. **整个目标 profile 的 coproduct 判据。**  零块可分当且仅当
   \(\tau=0\) 或 \(\tau=c\,v^{\otimes3}\)。证明中必须保留
   \((1,2)\) 因子的
   \(d(w)=av^3+bvw+cwv\)：链映射后 \(\ell z\) 与 \(z\ell\)
   是不同自由词，强迫 \(b=c=0\)。两个 nonminimal 正规形也都
   分解为 \((v,z)\) 因子与 \(w\) 因子的 free product。

## 证据等级与审计

- 两个 rank-one 包、零块 coproduct 包均经过独立只读审计，
  P0--P3 全绿；所有 check-only、manifest hash、UTF-8 与 TeX
  定界检查通过。
- 非零块包的初稿曾把 characteristic-two \(k\)-点稳定子误写成
  完整 group-scheme/quotient-stack 信息；独立审计发现后，冻结版
  已收缩到严格 \(k\)-有理结论，并补入 B5/B7 的非约化警告。
- rank-zero 包的初稿曾无条件把 \(\Gamma^3\) 与 ordinary
  \(\operatorname{Sym}^3\) 轨道等同；独立审计指出该句在特征三
  错误，冻结前已把 binary-cubic 识别严格限制到
  \(\operatorname{char}k\ne3\)。
- 既有五份 Lean 4.31 证书仍覆盖标准层反例、两个 rank-one 门、
  完整 53 槽，以及从生成元 square-zero 推广到全部有限稀疏
  \(\mathbf F_2\) 自由代数元素。既有 clean Rethlas 审计继续作为
  独立第三路线，精确复现 \(1096/80\) 与 minimal Hochschild 模型。

## 文献推进

新增并版本固定了 binary cubic 主资料。Cremona
arXiv:2212.02120 使用当前 v4；同时保留 v1 PDF/source 并记录
Hessian covariance 与 resultant 常数的版本修正。另下载并核读
Delone--Faddeev、四轨道几何、协变式、rational automorphism 与
untwisted 模空间的五篇 primary papers。隔离文献表、PDF、arXiv
source 与逐条引用说明位于
CodexAIGC.binary_cubic_boundary/CodexAIGC.literature/。

## 下一步

1. 给 imperfect characteristic two 的纯不可分 singular cubic
   algebras 制作显式参数表。
2. 完成 imperfect characteristic three 的 Frobenius-twisted
   rank-zero fiber 分类。
3. 研究整个 weighted coproduct 幺半群的 cancellation 与唯一分解；
   本 session 只完成目标 profile 的可分/不可分判据。
4. 把任意底环 tensor algebra、三角自同构作用和有限 80 轨道商
   包装为新的 Lean 抽象定理。
