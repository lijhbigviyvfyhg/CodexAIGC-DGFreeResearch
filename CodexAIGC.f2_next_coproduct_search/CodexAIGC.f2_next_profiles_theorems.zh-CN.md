# \(\mathbb F_2\) weighted DG free algebras：下一批 profiles、coproduct 与有限窗口 cancellation

## 0. 范围与结论等级

设
\[
A=T_{\mathbb F_2}(v_1,\ldots,v_n),\qquad |v_i|=w_i>0,
\]
微分次数为 \(+1\)，同构始终指保持权重、保持单位的严格 DG 代数同构。
在特征二中 Leibniz 符号消失，但程序仍按逐位置导子展开，不把自由词交换。

本包选择六个新的三生成元以内非平凡窗口，再加入一个四生成元窗口：
\[
(1,3),\ (2,3),\ (2,2,3),\ (2,3,3),\ (1,3,3),\ (1,2,3),
\quad (2,3,3,3).
\]

| ID | 结论 | 等级 | 重要性 | 相关性 |
|---|---|---:|---:|---:|
| NEXT-01 | 任意 profile 的参数位数、完整三角分次自同构群公式 | **proved** | 5/5 | 5/5 |
| NEXT-02 | 七个选中 profiles 的平方零集合与全部严格同构轨道 | **computed exactly, independently verified** | 5/5 | 5/5 |
| NEXT-03 | 所有 proper-profile coproduct 分解与递归原子多重集 | **computed exactly, independently verified** | 5/5 | 5/5 |
| NEXT-04 | 七个 target profiles、57 个稳定化映射中没有 cancellation 反例 | **finite-window theorem only** | 5/5 | 5/5 |
| NEXT-05 | 一般 weighted DG 同构幺半群具有 cancellation/Krull--Schmidt | **open; 本包不声称** | 5/5 | 5/5 |

---

## 1. 系统盘点与选择理由

对 profile \(\mathbf w=(w_1,\ldots,w_n)\)，令 \(c_{\mathbf w}(r)\) 为权重
\(r\) 的自由词数。它满足
\[
c(0)=1,\qquad c(r)=\sum_{i:r\ge w_i}c(r-w_i).
\]
因为 \(d(v_i)\in A_{w_i+1}\)，原始微分的参数位数是
\[
\boxed{N(\mathbf w)=\sum_i c_{\mathbf w}(w_i+1).}
\]

总生成元不超过 3、最高权重不超过 3 的完整盘点如下。`raw` 是
\(2^N\)，不是平方零解数。

| profile | bits | raw | \(|G_{\rm gr}|\) | 处理状态 |
|---|---:|---:|---:|---|
| (1) | 1 | 2 | 1 | 已覆盖 |
| (2) | 0 | 1 | 1 | 已覆盖 |
| (3) | 0 | 1 | 1 | 零微分因子 |
| (1,1) | 8 | 256 | 6 | 已覆盖 |
| (1,2) | 5 | 32 | 2 | 已覆盖；本包重算作因子回归 |
| (1,3) | 4 | 16 | 2 | **本包选择** |
| (2,2) | 0 | 1 | 6 | 零微分因子 |
| (2,3) | 2 | 4 | 1 | **本包选择** |
| (3,3) | 0 | 1 | 6 | 零微分因子 |
| (1,1,1) | 27 | 134,217,728 | 168 | deferred |
| (1,1,2) | 22 | 4,194,304 | 96 | 已覆盖 |
| (1,1,3) | 28 | 268,435,456 | 1,536 | deferred |
| (1,2,2) | 13 | 8,192 | 24 | 已覆盖 |
| (1,2,3) | 13 | 8,192 | 16 | **本包选择** |
| (1,3,3) | 11 | 2,048 | 24 | **本包选择** |
| (2,2,2) | 0 | 1 | 168 | 零微分因子 |
| (2,2,3) | 6 | 64 | 6 | **本包选择** |
| (2,3,3) | 4 | 16 | 6 | **本包选择** |
| (3,3,3) | 0 | 1 | 168 | 零微分因子 |
| (2,3,3,3) | 6 | 64 | 168 | **四生成元窗口** |

选择原则是先覆盖参数位最小但确有非零微分的新 profile，再加入能同时测试
线性 differential、二次项、较大 \(GL_3(2)\) 自同构群的四生成元窗口。
两个 deferred 项没有被抽样结果替代。

---

## 2. 完整分次自同构群与作用证书

把相同权重 \(r\) 的生成元空间记为 \(V_r\)，维数为 \(m_r\)；把权重
\(r\) 的长度至少 2 的自由词空间记为 \(D_r\)。不可分解商
\(Q(A)=A_+/(A_+)^2\) 强迫每个分次代数自同构唯一具有形式
\[
\boxed{
v\in V_r\longmapsto P_rv+h_r(v),
\qquad P_r\in GL(V_r),\quad h_r\in\operatorname{Hom}(V_r,D_r).
}
\]
反过来这种按权重三角的映射总可逆。因此
\[
\boxed{
|G_{\rm gr}(\mathbf w)|
=2^{\sum_r m_r\dim D_r}\prod_r|GL_{m_r}(\mathbb F_2)|.
}
\]

分类作用严格使用共轭
\[
d\longmapsto \phi d\phi^{-1}.
\]
主实现为每个 profile 构造完整群、复合表和双边逆，并对**每一个原始微分**及
**每一对有序群元素**验证作用律
\[
g\cdot(h\cdot d)=(gh)\cdot d.
\]
独立实现用 literal-word substitution 重新完成同一检查。

---

## 3. 平方零方程的生成方式

对每个生成元 \(v_i\)，允许的 \(d(v_i)\) 是权重 \(w_i+1\) 的全部自由词的
任意 \(\mathbb F_2\)-线性组合。对每个权重 \(w_i+2\) 的自由词 \(W\)，直接
展开 \(d^2(v_i)\) 并取 \([W]\) 系数，得到一个 \(\mathbb F_2\) 结构常数的
二次多项式。方程槽数为
\[
\boxed{E(\mathbf w)=\sum_i c_{\mathbf w}(w_i+2).}
\]
其中有些槽可能恒等为零；结果表同时记录总槽数和非零方程数。

全部逐自由词方程及 monomial index 证书冻结在
`CodexAIGC.f2_next_profiles_equations.json`。以下给出结构上最有用的压缩。

### 3.1 Profile \((1,3)\)

令 \(|x|=1,|y|=3\)，写
\[
dx=ax^2,\qquad dy=bx^4+cxy+eyx.
\]
六个自由词槽中三个非零方程为
\[
\boxed{b(c+e)=0,\qquad c(a+c)=0,\qquad e(a+e)=0.}
\]
完整群只有 \(y\mapsto y+s x^3\)，故阶为 2。

六个轨道代表为
\[
\begin{array}{c|c}
dx&dy\\\hline
0&0\\
x^2&0\\
0&x^4\\
x^2&xy\\
x^2&yx\\
x^2&xy+yx.
\end{array}
\]

### 3.2 Profiles \((2,3^m)\)，\(m=1,2,3\)

令 \(|x|=2\)，\(W\) 是 \(m\) 维的权重三生成元空间。一般微分唯一写成
\[
dx=r\in W,
\qquad
d(w)=\lambda(w)x^2\quad(w\in W),
\]
其中 \(r\in W,\lambda\in W^*\)。平方零条件为
\[
d^2x=\lambda(r)x^2,
\qquad
d^2w=\lambda(w)(rx+xr).
\]
自由词线性独立给出
\[
\boxed{\lambda=0\quad\text{或}\quad r=0.}
\]
所以平方零微分数为
\[
2^m+2^m-1.
\]
在 \(GL(W)\) 下恰有三类：零、\(r\ne0\)、\(\lambda\ne0\)。于是
\((2,3),(2,3,3),(2,3,3,3)\) 分别得到 \(3,3,3\) 个轨道，且后两者的
三个类全都可分解为一个 \((2,3)\) 因子与若干零微分的 degree-3 原子。

### 3.3 Profile \((2,2,3)\)

令 \(U=\langle x,y\rangle\) 位于权重二，\(|z|=3\)。一般微分为
\[
d(u)=\ell(u)z,\qquad dz=q\in U^{\otimes2}.
\]
方程是
\[
\ell(u)q=0,
\qquad
(\ell\otimes1)q\text{ 与 }(1\otimes\ell)q
\text{ 在 }zU,Uz\text{ 槽分别为零}.
\]
前一组已推出：若 \(\ell\ne0\)，则 \(q=0\)；若 \(\ell=0\)，任意
\(q\in U^{\otimes2}\) 均可。因此平方零点数为
\[
(2^2-1)+2^4=19.
\]
完整群为 \(GL_2(2)\)，得到七个轨道代表：
\[
\begin{array}{c|c|c}
dx&dy&dz\\\hline
0&0&0\\
z&0&0\\
0&0&x^2\\
0&0&xy\\
0&0&xy+yx\\
0&0&x^2+xy+yx\\
0&0&x^2+xy+y^2.
\end{array}
\]

### 3.4 Profile \((1,3,3)\)

令 \(|x|=1\)，\(W=\langle y,z\rangle\) 位于权重三。一般微分可坐标无关地
写成
\[
dx=ax^2,
\qquad
d(w)=\beta(w)x^4+xM(w)+N(w)x,
\]
其中
\[
a\in\mathbb F_2,\quad\beta\in W^*,\quad M,N\in\operatorname{End}(W),
\]
共 \(1+2+4+4=11\) 位。逐词比较给出
\[
\boxed{
M^2+aM=0,\quad N^2+aN=0,\quad MN+NM=0,\quad
\beta(M+N)=0.
}
\]
17 个方程槽中 14 个非零。完整群为
\[
W\longmapsto PW+h x^3,\qquad P\in GL_2(2),\ h\in\mathbb F_2^2,
\]
阶 24。精确结果是 116 个平方零点、17 个轨道；完整 17 个代表在 orbit
JSON 中逐项给出。

### 3.5 Profile \((1,2,3)\)

令 \(|x|=1,|y|=2,|z|=3\)，写
\[
\begin{aligned}
dx&=ax^2+by,\\
dy&=cx^3+pxy+qyx+rz,\\
dz&=s_0x^4+s_1x^2y+s_2xyx+s_3xz+s_4yx^2+s_5y^2+s_6zx.
\end{aligned}
\]
这是 13 位。完整三角群为
\[
y\mapsto y+\epsilon x^2,\qquad
z\mapsto z+t_0x^3+t_1xy+t_2yx,
\]
阶 \(2^{1+3}=16\)。24 个自由词槽全部给出非零方程。为防止任何符号或
槽位歧义，列出如下：
\[
\begin{array}{c|l}
d^2x:xxx&bc\\
d^2x:xy&b(a+p)\\
d^2x:yx&b(a+q)\\
d^2x:z&br\\\hline
d^2y:x^4&c(a+p+q)+rs_0\\
d^2y:x^2y&ap+bc+p^2+rs_1\\
d^2y:xyx&bc+rs_2\\
d^2y:xz&r(p+s_3)\\
d^2y:yx^2&aq+bc+q^2+rs_4\\
d^2y:y^2&b(p+q)+rs_5\\
d^2y:zx&r(q+s_6)
\end{array}
\]
以及
\[
\begin{array}{c|l}
d^2z:x^5&c(s_1+s_2+s_4)+s_0(s_3+s_6)\\
d^2z:x^3y&bs_0+cs_5+ps_1+s_1s_3\\
d^2z:x^2yx&as_2+bs_0+ps_2+qs_1+s_1s_6+s_2s_3\\
d^2z:x^2z&as_3+rs_1+s_3^2\\
d^2z:xyx^2&as_2+bs_0+ps_4+qs_2+s_2s_6+s_3s_4\\
d^2z:xy^2&b(s_1+s_2)+ps_5+s_3s_5\\
d^2z:xzx&rs_2\\
d^2z:yx^3&bs_0+cs_5+qs_4+s_4s_6\\
d^2z:yxy&b(s_1+s_4)+(p+q)s_5\\
d^2z:y^2x&b(s_2+s_4)+qs_5+s_5s_6\\
d^2z:yz&bs_3+rs_5\\
d^2z:zx^2&as_6+rs_4+s_6^2\\
d^2z:zy&bs_6+rs_5.
\end{array}
\]
每个右侧均等于零。穷举得 168 个平方零点、45 个轨道。

---

## 4. 精确轨道、Burnside 与稳定子

| profile | bits | 方程槽/非零 | square-zero | \(|G|\) | 轨道 | orbit-size histogram | Burnside sum |
|---|---:|---:|---:|---:|---:|---|---:|
| (1,3) | 4 | 6/3 | 8 | 2 | 6 | \(1^4,2^2\) | 12 |
| (2,3) | 2 | 3/3 | 3 | 1 | 3 | \(1^3\) | 3 |
| (2,2,3) | 6 | 12/12 | 19 | 6 | 7 | \(1^2,2^1,3^3,6^1\) | 42 |
| (2,3,3) | 4 | 9/9 | 7 | 6 | 3 | \(1^1,3^2\) | 18 |
| (1,3,3) | 11 | 17/14 | 116 | 24 | 17 | \(1^3,3^3,4^2,6^4,12^4,24^1\) | 408 |
| (1,2,3) | 13 | 24/24 | 168 | 16 | 45 | \(1^8,2^{20},4^4,8^{13}\) | 720 |
| (2,3,3,3) | 6 | 19/19 | 15 | 168 | 3 | \(1^1,7^2\) | 504 |

每行均满足
\[
\sum_{g\in G}|\operatorname{Fix}_{\mathcal Z}(g)|
=|G|\cdot|\mathcal Z/G|.
\]
JSON 保存每个群元素的生成元像、固定点数，以及每个轨道代表的 orbit/stabilizer
大小；独立程序重新计算后逐项核对固定点 multiset、轨道大小和稳定子 histogram。

---

## 5. Coproduct、proper-profile 分解与递归原子

在 connected unital associative DG 代数范畴，两个自由对象的 coproduct 是
\[
T(V)*_{\mathbb F_2}T(W)\cong T(V\oplus W),
\]
微分是 block extension。因此一个给定 profile 的 proper coproduct 分解只能
来自生成元 profile 多重集的非平凡二分。

对每个 target，本包穷尽：

1. 所有 unordered proper-profile splits；
2. 两个因子的所有 DG 轨道对；
3. 相应 block differential 在 target 的**完整三角自同构群**下的轨道；
4. 继续递归直到单生成元或没有 proper block witness 的原子。

结果：

| profile | 总轨道 | decomposable | indecomposable atoms | 原子多重集歧义 |
|---|---:|---:|---:|---:|
| (1,3) | 6 | 2 | 4 | 0 |
| (2,3) | 3 | 1 | 2 | 0 |
| (2,2,3) | 7 | 3 | 4 | 0 |
| (2,3,3) | 3 | 3 | 0 | 0 |
| (1,3,3) | 17 | 6 | 11 | 0 |
| (1,2,3) | 45 | 15 | 30 | 0 |
| (2,3,3,3) | 3 | 3 | 0 | 0 |

“歧义 0”是该有限闭合窗口内逐 block witness 得到的精确结论。它没有证明
任意更大 profile 的原子分解唯一。

---

## 6. 有限窗口 cancellation 搜索

若固定公共因子 \(C\)，则 profile 是同构不变量，所以潜在反例
\[
A*_kC\cong B*_kC,\qquad A\not\cong B
\]
中的 \(A,B\) 必须具有相同 profile。本包对七个 target 的每个有序分拆
\[
\operatorname{profile}(A)+\operatorname{profile}(C)
=\operatorname{profile}(\text{target})
\]
及每个非空公共因子轨道 \([C]\)，完整计算稳定化映射
\[
[A]\longmapsto[A*C].
\]

总计检查 57 个这种映射，结果全部单射：
\[
\boxed{\text{该七-profile F}_2\text{ 窗口内 cancellation 反例数}=0.}
\]

逻辑边界必须保留：这不是一般 weighted cancellation 定理，也没有覆盖
deferred 的 \((1,1,1)\)、\((1,1,3)\) 或任何更大 profile。此前
\((1,1,2)\)、\((1,2,2)\) 的独立 0-反例结果属于另外的冻结包，本包没有用
它们扩大当前 57-map 结论的量词。

---

## 7. 两套实现与复现

主实现采用整数 bit-mask 多项式：

```powershell
python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.f2_next_coproduct_search\CodexAIGC.enumerate_f2_next_profiles.py" --check-only
```

独立实现不 import 主实现，采用 literal strings 的 `frozenset` 多项式、对称差
加法和字符串拼接乘法：

```powershell
python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.f2_next_coproduct_search\CodexAIGC.verify_f2_next_profiles_independent.py" --check-only
```

独立实现重新检查：

- 每个原始微分的 \(d^2\)；
- 主实现给出的每一个 ANF 方程；
- 完整群闭包、双边逆、每个 raw state 上的作用律；
- 轨道、稳定子、Burnside fixed-point multiset；
- 所有 proper coproduct 分解、递归原子多重集；
- 57 个 cancellation 稳定化映射。

两者当前均为 `PASS`。文件 SHA256 与冻结命令见 manifest。

---

## 8. 下一步，不在本包结论内

1. 用三维结合代数分类或 SAT/分层方法处理标准 profile \((1,1,1)\)，避免直接
   扫描 \(2^{27}\) 后再乘 168 个群元素。
2. 对 \((1,1,3)\) 先按 degree-one 二维结合代数轨道分层，再求 degree-three
   模块/Hochschild 数据；直接 raw 空间有 \(2^{28}\)。
3. 最小可能真正检验 weighted cancellation 的四生成元窗口不应只限于
   \((2,3^3)\) 的线性-二次退化族；可继续考察 \((1,2,2,3)\) 或按原子因子
   稳定子筛选候选，而不是盲扫全部参数。

在这些步骤完成前，“一般 weighted Krull--Schmidt/cancellation”仍保持 open。
