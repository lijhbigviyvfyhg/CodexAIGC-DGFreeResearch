# arXiv:1711.01156v1 中文逐页审计

审计对象：X.-F. Mao、X.-D. Gao、Y.-N. Yang、J.-H. Chen，*DG polynomial algebras and their homological properties*，arXiv:1711.01156v1。页码均指 PDF 物理页。标签含义：`[原文]` 只转述论文；`[复算]` 是本次独立推导或小例检验；`[疑点]` 是尚不能接受的论证、错误或需要额外来源的命题。全文文本覆盖 20/20 页；公式密集的第 2–19 页均由 PDF 渲染图逐页核对，首尾叙述/参考文献页由原 PDF 文本与版面共同核对。

## 第 1 页

`[原文]` 摘要定义 DG polynomial algebra 为底层分次代数 `k[x_1,...,x_n]`、所有生成元 cohomological degree 为 1 的 connected cochain DG algebra，并预告微分分类、自同构群、同构问题、形式性、光滑性、Gorenstein 与 Calabi–Yau 结论；引言把问题放在 connected DG algebra 的同调性质研究中，并陈述“所有此类代数 homologically smooth、Gorestein，非零微分时 Calabi–Yau”。`[复算]` 本页没有证明可检验，结论必须以后文为依据。`[疑点]` “Gorestein”是拼写错误；更重要的是，摘要中的普遍光滑/Gorenstein/CY 断言会被第 12 页的错误上同调环计算破坏，不能作为可靠结论引用。

## 第 2 页

`[原文]` Theorem A 给出 `d(x_i)=\sum_j t_j x_i x_j`（利用普通交换性也写成按指标排列的形式）；Theorem B 声称两参数向量满足 `t'=tM` 才同构，于是只有零向量与非零向量两个轨道，自同构群是参数行向量的稳定子。随后把非平凡正规形 `A(1,0,...,0)` 的上同调写成由所有 `x_i x_j (2\le i\le j\le n)` 的类生成的“polynomial algebra”，并据此预告形式、光滑与 Gorenstein。`[复算]` 令 `L=\sum_jt_jx_j`，则公式就是 `d(x_i)=x_iL`；基变换确实给 `t'=tM`，`GL_n(k)` 对非零行向量传递。`[疑点]` 二次类确实生成上同调，但当 `n\ge3` 并不代数独立，例如 `n=3` 时 `[x_2^2][x_3^2]=[x_2x_3]^2`；本页对 Proposition 5.1 的摘要已包含全文的核心错误。

## 第 3 页

`[原文]` Theorem C 声称若 `H(A)` 是由 `m` 个 central degree-2 cocycle classes 自由生成的多项式环，则 `A` 为 `(-m)`-Calabi–Yau；Theorem D 对 central degree-1 生成元声称 Koszul、homologically smooth、Gorenstein，且满足奇偶性的 0-Calabi–Yau 判别。本页随后固定代数闭、特征零的底域，给出 suspension、graded opposite、cochain differential 与上同调约定。`[复算]` graded opposite 的乘法确为 `a *_op b=(-1)^{|a||b|}ba`，这对第 6 节双模符号以及与 1805.02001 的 rank-one 比较都关键。`[疑点]` Theorem D 的假设使用 `m` 个生成元，结论却写“iff `n` is odd”；第 16 页正式 Theorem 6.4 写的是 `m`，故这里是明确的变量笔误。

## 第 4 页

`[原文]` 本页定义 DG 同构/拟同构、compact、Gorenstein、formal、Koszul、homologically smooth 与 `n`-Calabi–Yau，其中采用 `RHom_{A^e}(A,A^e)\simeq\Sigma^{-n}A` 的符号；随后开始 Theorem 3.1，完整陈述所有微分均由向量 `t=(t_1,...,t_n)` 给出。`[复算]` 该 CY 符号约定意味着后来得到 `RHom\simeq\Sigma^mA` 时应称为 `(-m)`-CY，论文在 Theorem 6.2 的方向一致。对 Theorem 3.1，可用比原文更短的验证：普通交换关系要求 `d(x_j)x_k=x_jd(x_k)`，从而所有 `d(x_i)/x_i` 是同一个线性式 `L`。`[疑点]` 本页定义本身未见冲突，但后文若要从上同调环推出 smooth/Gorenstein，必须先正确识别该环。

## 第 5 页

`[原文]` Theorem 3.1 的证明把 `d(x_i)` 展开为所有二次单项式的线性组合，以 `d^2(x_i)=0` 和交换关系理想在 `d` 下稳定为条件，开始逐项比较 `d(x_jx_k-x_kx_j)` 的三次单项式系数。`[复算]` 视觉核验确认公式使用的是普通交换多项式代数而非 graded-commutative 代数；由于生成元度数为 1，Leibniz 符号使该差成为 `2(d(x_j)x_k-x_jd(x_k))`，特征零假设在这里实际被使用。`[疑点]` 系数记号的一处句读/指标范围排版不清，但未改变后续方程；原证明很长，宜用 UFD 中 `gcd(x_i,x_j)=1` 的整除论证替代。

## 第 6 页

`[原文]` 本页继续把上一页的表达式拆成 `R_1,R_2,S_1,S_2`，按是否含 `x_j,x_k` 比较三次项，推导大量结构常数消失与相等条件。`[复算]` 对任意 `j\ne k`，条件 `d(x_j)x_k=x_jd(x_k)` 先给 `x_j\mid d(x_j)`，再给 `d(x_j)/x_j=d(x_k)/x_k`；因 `d(x_j)` 是二次齐次式，共同比值只能是一次齐次式 `L`。这与页面的系数消失/相等模式相符。`[疑点]` 未发现改变结论的漏项，但逐项论证的可审计性显著低于上述整除证明。

## 第 7 页

`[原文]` 系数比较收束为方程组 (2)，设 `t_i=c^1_{1,i}` 后得到方程 (3)：`d(x_i)=\sum_{j<i}t_jx_jx_i+t_ix_i^2+\sum_{j>i}t_jx_ix_j=x_iL`；随后展开 `d^2(x_i)`。`[复算]` 由 `d(x_i)=x_iL` 直接有 `d(L)=\sum_it_id(x_i)=L^2`，故 `d^2(x_i)=d(x_iL)=x_iL^2-x_id(L)=0`，确认本页结论正确。`[疑点]` 无实质性问题；原文的多重求和消去可以被这一行恒等式完全替代。

## 第 8 页

`[原文]` 本页完成多重求和的抵消，证明任意参数 `t` 都给平方为零且保持交换关系的微分，并以 Definition 3.2 定义 `A(t_1,...,t_n)` 与参数空间 `\Omega\cong\mathbb A^n_k`。`[复算]` `d(L)=L^2` 同时验证平方为零；对交换关系，`d(x_ix_j-x_jx_i)=0` 也由普通交换性与同一个 `L` 立即得到。因此 Theorem 3.1 的必要性、充分性均成立。`[疑点]` 无。

## 第 9 页

`[原文]` Theorem 4.1 开始证明同构判据。任一分次 DG 同构在一次生成元空间上由 `M\in GL_n(k)` 给出，链映射条件分别计算 `d'f(x_i)` 与 `fd(x_i)`，准备推出参数变换。`[复算]` 若把生成元列向量记为 `x`，微分为逐分量 `d(x_i)=x_i(t x)`；代换 `x=Mx'` 后公共线性式变为 `(tM)x'`，所以目标参数必须是 `t'=tM`。`[疑点]` 无。

## 第 10 页

`[原文]` 本页完成两个链映射表达式的比较，从 `M` 可逆推出 `t'_s=\sum_ja_{js}t_j`，并反向证明满足 `t'=tM` 的线性基变换延拓为普通交换多项式代数的 DG 同构。`[复算]` 该条件既必要又充分，且矩阵方向与页面公式一致。`[疑点]` 无。

## 第 11 页

`[原文]` Corollary 4.2 用显式可逆矩阵把每个非零参数向量移到 `(1,0,...,0)`；Corollary 4.3 给自同构稳定子。第 5 节随后开始计算正规形 `d(x_i)=x_1x_i` 的上同调，Proposition 5.1 把它称作由所有二次单项式类 `[x_ix_j] (2\le i\le j\le n)` 自由生成的 polynomial algebra。`[复算]` 两轨道与稳定子结论正确；`d(x_ix_j)=0` 也正确。`[疑点]` “由这些类生成”正确，但“polynomial algebra/自由生成”在 `n\ge3` 时错误，关系从最小例 `n=3` 已出现。

## 第 12 页

`[原文]` 论文计算偶数次上同调由不含 `x_1` 的偶数总次数单项式张成、奇数次上同调为零，随后却把这些二次类视为代数独立，断言 `gl.dim H(A)=n(n-1)/2`，并在 Theorem 5.2 推出所有 DG polynomial algebra formal、homologically smooth、Gorenstein；形式性通过把上同调生成元送到相应二次 cocycle 的映射实现。`[复算]` 对齐次 `f\in A^q`，Leibniz 逐因子求和给 `d(f)=0`（`q` 偶）及 `d(f)=x_1f`（`q` 奇），故精确答案是 `H^{2q}(A)\cong k[x_2,...,x_n]_{2q}`、`H^{2q+1}(A)=0`，即 `H(A)\cong k[x_2,...,x_n]^{(2)}`（二次 Veronese 子环）。例如 `n=3` 时它是 `k[a,b,c]/(ac-b^2)`，而不是三元多项式环；次数 4 的实际维数为 5，自由三元二次生成元会给 6。修正后的 Veronese 环仍自然嵌入 `A` 并给拟同构，所以形式性成立。`[疑点]` 非平凡情形 `n\ge3` 的 homological smoothness 为假：Veronese 锥顶奇异，形式性把该非光滑性传回 `A`；Gorenstein 也并非总成立，令 `m=n-1`，标准 canonical-module 计算给 `m\ge2` 时仅 `m` 偶数为 Gorenstein，另有 `m=0,1` 的低维例外，故至少所有偶数 `n\ge4` 反例。页面两处 “Theorem 5.1” 应为 Proposition 5.1。

## 第 13 页

`[原文]` 第 6 节先重申错误的 Theorem 5.2，再在 Remark 6.1 写出 `H(A^e)=H(A)^e` 的带符号乘法。Theorem 6.2 在“上同调确为由 central degree-2 cocycles 自由生成的多项式环”这一假设下，构造左 Koszul `H(A)^e`-resolution 与 Eilenberg–Moore 提升 `F`，由有限半基得 homological smoothness。`[复算]` degree 2 为偶数，显示的 Koszul 差分 `y_i\otimes1-1\otimes y_i` 及悬移度数相容；`m=1` 时直接退化为长度一分解并给后述 `\Sigma A` 的双模对偶。`[疑点]` 该定理是条件命题，本页构造未依赖 Proposition 5.1；问题只发生在之后把实际 Veronese 环误当成满足其假设。

## 第 14 页

`[原文]` 论文写出右 `H(A)^e`-resolution `G`、其 Eilenberg–Moore 提升、悬移 `\Sigma^mG`，再计算 `Hom_{A^e}(F,A^e)` 的半自由基与差分。`[复算]` 视觉核验了左右乘法次序、degree-2 偶性与 dual differential 的符号；它们与第 13 页的 Koszul 复形配对模式一致。`[疑点]` “From the free resolution (6)” 是交叉引用错误：本处可见的右分解编号为 (5)，(6) 到第 17 页才出现。

## 第 15 页

`[原文]` 通过补指标集合定义 `(A^e)^{op}`-线性映射 `\theta:Hom_{A^e}(F,A^e)\to\Sigma^mG`，逐项核对它是链映射并得 `RHom_{A^e}(A,A^e)\simeq\Sigma^mA`，故按本论文约定为 `(-m)`-CY；Corollary 6.3 随即声称所有非平凡 `A(t)` 都是 `-n(n-1)/2`-CY。`[复算]` 条件 Theorem 6.2 的 shift 方向正确。`[疑点]` Corollary 6.3 对 `n\ge3` 无效，因为其输入并非自由多项式环；更强地，修正后的上同调 Veronese 环在 `n\ge3` 的锥顶奇异，故形式的 `A` 不 homologically smooth，按定义不可能是任意维数的 Calabi–Yau。`n=1,2` 不受此反例影响。

## 第 16 页

`[原文]` 本页用 Corollary 4.2、所谓 Proposition 5.1 与 Theorem 6.2 完成 Corollary 6.3，随后陈述 Theorem 6.4：若上同调由 `m` 个 central degree-1 cocycles 自由生成，则 `A` Koszul、smooth、Gorenstein，且 0-CY 当且仅当 `m` 奇。证明先引用已有提升定理，再建立带 `(-1)^k` 的 Koszul/Eilenberg–Moore 左分解及其 dual。`[复算]` 该条件命题与错误 Veronese 计算逻辑独立；`m=1` 的差分化为 `y\otimes1-1\otimes y`，与 rank-one 直接双模计算一致。`[疑点]` Corollary 6.3 的证明第一行“By Theorem 5.1”应为 Proposition 5.1，而且即使改编号也不能修复错误应用。

## 第 17 页

`[原文]` 对偶复形差分写出后，论文处理偶数 `m=2t`：若 `Hom_{A^e}(F,A^e)\simeq A`，利用 minimal semi-free model 把拟同构严格化；顶基映到非零标量 `a_0`，邻接基的链映射条件产生 `2a_0y_j`，与特征零矛盾。随后开始奇数 `m` 的右分解 (6)。`[复算]` 在最小偶数例 `m=2` 中，`(-1)^{m-1}=-1` 正好把两端项变成和，右作用给 `2a_0y_j`，页面的奇偶机制正确。`[疑点]` 页面文字说偶数时“not a Calabi–Yau DG algebra”，实际证明直接排除的是 `RHom\simeq A`，即非 0-CY；Theorem 6.4 的正式陈述也只有 0-CY 判别。若要排除所有非零 shift，需再给次数论证，原文未明说。

## 第 18 页

`[原文]` 奇数 `m=2t-1` 时，本页写出右 Koszul/Eilenberg–Moore resolution `G`，定义补指标映射 `\theta:Hom_{A^e}(F,A^e)\to G`，并核对顶基与 `1^*` 的链映射符号；奇数性把 `1\otimes y_i+(-1)^my_i\otimes1` 化为差。`[复算]` 对 `m=1` 公式直接给 `\theta((\Sigma e)^*)=1`、`\theta(1^*)=\Sigma\lambda`，无额外 shift，确认 rank-one 零微分多项式代数为 0-CY。`[疑点]` 一般补指标符号已按渲染页逐项比对，未发现可见冲突，但本次未将整套分解形式化到证明助手中。

## 第 19 页

`[原文]` 页面完成一般基元的链映射符号比较，得 `RHom_{A^e}(A,A^e)\simeq A`；Corollary 6.5 因此称零微分 DG polynomial algebra Koszul、smooth、Gorenstein，且恰在生成元个数为奇数时 0-CY。Remark 6.6 强调 central cocycle 假设不可省，随后进入致谢与参考文献。`[复算]` rank-one 结论与独立双模计算完全一致，也是它与 arXiv:1805.02001v1 发生直接逻辑冲突的交集。`[疑点]` Theorem 6.4 的一般链同构在当前符号约定下未见错误；其结论不能反向用于第 12 页的 degree-2 Veronese 环。

## 第 20 页

`[原文]` 本页给出余下参考文献与作者信息，核心来源包括 Ginzburg、He–Mao、He–Wu、Mao–Wu、Van den Bergh 等。`[复算]` 经 arXiv 官方记录核验，`[Gin]` 应为 Victor Ginzburg，题名 *Calabi-Yau algebras*，arXiv:`math/0612139v3`；原文写成 “V. Ginzberg, Calabi-Yau algebra, math.AG/0612.139 v3”，作者拼写、题名单复数与 arXiv 号格式均错。该官方版本已作为本次参考文献扫描唯一新增条目下载，但未宣称完成其 79 页全文审计。`[疑点]` `[AFH]` 等条目还有拼写/出版状态问题，因与本次核心错误无直接关系，未扩张为额外论文任务。

## 总结判定

分类链 `Theorem 3.1 → Theorem 4.1 → Corollaries 4.2/4.3` 可接受；第 5 节的正确上同调是二次 Veronese 子环而非自由多项式环。故 Theorem 5.2 仅“formal”部分普遍保留，非平凡情形的 smooth/Gorenstein 需要按 `n` 修正；Corollary 6.3 在 `n\ge3` 失效。Theorems 6.2 与 6.4 是有明确“上同调确为自由多项式环”假设的独立条件命题，本次公式/符号审计未发现反例，但未做 Lean 形式化。
