# 权重 \((1,1,2)\) 的 DG 自由结合代数：任意域基线

**冻结范围。** 设 \(k\) 为任意域，
\[
A=T_k(U\oplus kz),\qquad U=kx\oplus ky,
\qquad |x|=|y|=1,\quad |z|=2.
\]
这里 \(T\) 是带单位的自由结合张量代数，\(A_0=k\)，微分次数为
\(+1\)，并严格采用上同调符号
\[
d(ab)=d(a)b+(-1)^{|a|}a\,d(b).
\]
本文只讨论保持权重的 DG 代数同构。所有公式先在 \(\mathbb Z\) 上按
符号推导，因而可专化到任意特征；特征二的无符号公式在第 7 节单列。

---

## 1. 结论总览与可信度

| ID | 结论 | 状态 | 重要性 | 相关性 |
|---|---|---:|---:|---:|
| GF112-01 | 一般微分由 22 个标量给出，\(d^2=0\) 等价于 53 个自由词槽上的 8 组张量方程 | **proved + symbolic-checked** | 5/5 | 5/5 |
| GF112-02 | 完整分次自同构为 \(u\mapsto Pu,\ z\mapsto\gamma z+h\)；给出一般特征下的完整作用公式 | **proved** | 5/5 | 5/5 |
| GF112-03 | 非极小层 \(\ell\ne0\) 在每一个域上都恰有两类：\(dw=0\) 与 \(dw=w^2\) | **proved** | 5/5 | 5/5 |
| GF112-04 | 非零参数 \(\lambda\) 在任意域上显式归一为 1；零/非零由 \(H^1\) 区分 | **proved + symbolic-checked** | 5/5 | 5/5 |
| GF112-05 | 极小层等价于二维结合非幺代数、**有序**左右 characters 与三阶 Hochschild 类，再除以代数自同构和 \(k^\times\) 标度 | **proved** | 5/5 | 5/5 |
| GF112-06 | \(dz=\tau+Lz+zR\) 中一般特征下右 character 是 \(\chi_R=-R\)，不是 \(R\)；特征二时二者相同 | **proved + symbolic-checked** | 5/5 | 5/5 |
| GF112-07 | 对任意指定域列出极小层的所有具体轨道数/正规形 | **open/computational program** | 4/5 | 4/5 |
| GF112-08 | 一般域下总同构类的 Krull--Schmidt/消去性质 | **conjectural/open** | 3/5 | 3/5 |

这里的 “proved” 是逐自由词比较的代数证明；“symbolic-checked” 指随附程序用
第二套直接 Leibniz 展开在 \(\mathbb Z\) 上复核，不能代替证明，但能捕捉符号错误。

---

## 2. 一般微分与 22 个参数

按权重分解
\[
A_2=U^{\otimes2}\oplus kz,
\qquad
A_3=U^{\otimes3}\oplus Uz\oplus zU.
\]
所以每个次数 \(+1\) 的分次导子唯一写成
\[
\boxed{
d(u)=q(u)+\ell(u)z\quad(u\in U),
\qquad
d(z)=\tau+Lz+zR,
}
\]
其中
\[
q:U\longrightarrow U^{\otimes2},\qquad
\ell\in U^*,\qquad
\tau\in U^{\otimes3},\qquad L,R\in U.
\]
参数数目是
\[
\dim\operatorname{Hom}(U,U^{\otimes2})+dim U^*
+\dim U^{\otimes3}+2\dim U=8+2+8+4=22.
\]
这既没有假设极小，也没有假设特征。

记
\[
D_q^{(3)}=q\otimes1\otimes1-1\otimes q\otimes1
+1\otimes1\otimes q.
\]

### 定理 2.1：一般域的全部平方零方程

上述导子满足 \(d^2=0\)，当且仅当下列方程全部成立。对每个
\(u\in U\)，
\[
\tag{U3}
(q\otimes1-1\otimes q)q(u)+\ell(u)\tau=0,
\]
\[
\tag{Uz}
-(1\otimes\ell)q(u)+\ell(u)L=0,
\]
\[
\tag{zU}
(\ell\otimes1)q(u)+\ell(u)R=0.
\]
而 \(d^2z=0\) 等价于
\[
\tag{U4}
D_q^{(3)}\tau-L\otimes\tau+\tau\otimes R=0,
\]
\[
\tag{UUz}
(1\otimes1\otimes\ell)\tau+q(L)-L\otimes L=0,
\]
\[
\tag{UzU}
(1\otimes\ell\otimes1)\tau=0,
\]
\[
\tag{zUU}
(\ell\otimes1\otimes1)\tau+q(R)+R\otimes R=0,
\]
\[
\tag{zz}
\ell(L)+\ell(R)=0.
\]

#### 推导

若 \(q(u)=\sum v_iw_i\)，则
\[
d(q(u))=\sum\bigl(d(v_i)w_i-v_i d(w_i)\bigr).
\]
把 \(U^3,Uz,zU\) 三个互不相交的自由词空间分别比较，立即得到
(U3)、(Uz)、(zU)。另一方面
\[
\begin{aligned}
d(\tau)&=D_q^{(3)}\tau
+z(\ell\otimes1\otimes1)\tau
-\operatorname{ins}_{UzU}\!\bigl((1\otimes\ell\otimes1)\tau\bigr)
+\bigl((1\otimes1\otimes\ell)\tau\bigr)z,\\
d(Lz)&=q(L)z+\ell(L)z^2-L\tau-L^2z-LzR,\\
d(zR)&=\tau R+LzR+zR^2+zq(R)+\ell(R)z^2.
\end{aligned}
\]
两项 \(-LzR\) 与 \(+LzR\) 在每个特征中相消。再按
\[
A_4=U^4\oplus U^2z\oplus UzU\oplus zU^2\oplus kz^2
\]
比较，即得其余五式。

#### 为什么仍是 53 个系数槽

对 \(x,y\) 各自，\(d^2u\) 有 \(8+2+2=12\) 个自由词槽，共 24 个；
\(d^2z\) 有 \(16+4+4+4+1=29\) 个槽，共
\[
24+29=53.
\]
“53”指自由词系数方程的数量，不声称这些多项式在代数几何意义下独立。

---

## 3. 完整分次自同构群

### 定理 3.1：三角正规形

每个保持权重的分次代数自同构唯一写成
\[
\boxed{
\phi_{P,\gamma,h}(u)=Pu,\qquad
\phi_{P,\gamma,h}(z)=\gamma z+h,
}
\]
其中
\[
P\in GL(U),\qquad \gamma\in k^\times,
\qquad h\in U^{\otimes2}.
\]

证明只需考察不可分解商
\(Q(A)=A_+/(A_+)^2\)：次数一部分强迫 \(P\) 可逆；次数二中 \(z\)
的不可分解系数强迫 \(\gamma\ne0\)，剩余项只能是任意二次词 \(h\)。
反过来，任何这样的三角映射都有三角逆。

若复合中右边的映射先作用，则
\[
(P,\gamma,h)(Q,\delta,g)
=\bigl(PQ,\gamma\delta,\delta h+P^{\otimes2}g\bigr).
\]
因此这是维数 \(4+1+4=9\) 的线性代数群。若 \(k=\mathbb F_q\)，其阶为
\[
q^4(q-1)|GL_2(\mathbb F_q)|
=q^4(q-1)(q^2-1)(q^2-q).
\]
在 \(q=2\) 时恢复 \(16\cdot1\cdot6=96\)。

### 定理 3.2：一般特征下的作用公式

固定约定
\[
d'=\phi_{P,\gamma,h}\,d\,\phi_{P,\gamma,h}^{-1},
\qquad d'\phi=\phi d.
\]
将 \(d'\) 的数据记作 \((q',\ell',\tau',L',R')\)，则
\[
\boxed{\ell'=\gamma\ell P^{-1}},
\]
\[
\boxed{
q'=P^{\otimes2}qP^{-1}+h(\ell P^{-1})
=P^{\otimes2}qP^{-1}+\gamma^{-1}h\ell',
}
\]
其中 \((h\eta)(u)=\eta(u)h\)，并且
\[
\boxed{
L'=PL+\gamma^{-1}(1\otimes\ell')h,
\qquad
R'=PR-\gamma^{-1}(\ell'\otimes1)h,
}
\]
\[
\boxed{
\tau'=\gamma^{-1}\left[
P^{\otimes3}\tau+(PL)\otimes h+h\otimes(PR)
-(q'\otimes1-1\otimes q')h
\right].
}
\]

这些式子直接来自比较 \(d'(Pu)=\phi d(u)\) 和
\(d'(\gamma z+h)=\phi d(z)\)。特别地
\[
d'h=(q'\otimes1-1\otimes q')h
+z(\ell'\otimes1)h-(1\otimes\ell')h\,z,
\]
所以 \(R'\) 前面的负号在特征不等于二时不可删除。

由 \(\ell'=\gamma\ell P^{-1}\) 可见 \(\ell=0\) 与 \(\ell\ne0\)
是同构不变量；这分别称为极小层和 rank-one/非极小层。

---

## 4. 非极小层在任意域上恰有两类

### 定理 4.1

对每一个域 \(k\)，所有 \(\ell\ne0\) 的平方零微分恰有两个 DG 同构类：
\[
\boxed{
A_0:\quad dv=z,\quad dz=0,\quad dw=0,
}
\]
和
\[
\boxed{
A_1:\quad dv=z,\quad dz=0,\quad dw=w^2.
}
\]
因此 \(\mathbb F_2\) 枚举中出现的“两类”在任意特征、任意域扩张下都
**既不合并，也不分裂**。

### 证明：先消去所有非规范系数

取基 \(v,w\) 使
\[
\ell(v)=1,\qquad\ell(w)=0.
\]
写 \(dv=z+Q\)，其中 \(Q\in U^{\otimes2}\)，并作合法的三角生成元替换
\[
Z=z+Q=dv.
\]
于是
\[
dv=Z,\qquad dZ=d^2v=0.
\]
由于 \(\ell(w)=0\)，必有
\[
dw=Av^2+Bvw+Cwv+Dw^2=:p.
\]
用带符号 Leibniz 规则展开：
\[
\begin{aligned}
d^2w={}&A(Zv-vZ)+B(Zw-vp)\\
&+C(pv-wZ)+D(pw-wp).
\end{aligned}
\]
自由词 \(Zv,vZ,Zw,wZ\) 互异，其系数分别迫使
\[
A=B=C=0.
\]
故 \(dw=Dw^2\)。反过来
\[
d(w^2)=D(w^2w-ww^2)=0,
\]
所以每个 \(D\in k\) 都确实给出平方零微分。

### 显式参数变换律与非零归一化

在正规形中作生成元标度
\[
W=\mu w,\qquad \mu\in k^\times.
\]
则
\[
dW=\mu D w^2=\frac{D}{\mu}W^2.
\]
因此参数变换律是
\[
\boxed{D\longmapsto D/\mu.}
\]
若 \(D\ne0\)，显式取 \(\mu=D\)，即 \(W=Dw\)，便得到
\[
dW=W^2.
\]
这给出了任意两个非零参数之间的实际生成元同构，而不只是轨道计数。

### 零类与非零类不可能同构

次数一没有边界。对 \(A_D\)，
\[
d(av+bw)=az+bDw^2.
\]
当 \(D=0\) 时 \(H^1(A_D)=kw\)；当 \(D\ne0\) 时
\(H^1(A_D)=0\)。所以零/非零参数不能同构。

还可直接写出两个正规形的自同构：
\[
\begin{array}{ll}
A_0:&v\mapsto av+bw,\quad w\mapsto ew,\quad z\mapsto az,
\quad a,e\in k^\times, b\in k;\\[2mm]
A_1:&v\mapsto av+bw,\quad w\mapsto w,\quad
z\mapsto az+bw^2,
\quad a\in k^\times, b\in k.
\end{array}
\]
这也直接说明没有遗漏由 \(v,w,z\) 的独立标度或三角换基造成的额外识别。

---

## 5. 极小层：二维代数、左右 characters 与 \(HH^3_{\mathrm{nu}}\)

现在令 \(\ell=0\)。为使左右作用与 Hochschild 符号完全一致，**不要**
继续把右侧系数本身命名为右 character，而应定义
\[
\boxed{\chi_L=L,
\qquad \chi_R=-R.}
\]
于是微分写成最稳定的形式
\[
\boxed{
d(u)=q(u),
\qquad
d(z)=\tau+\chi_Lz-z\chi_R.
}
\]

### 5.1 二维结合非幺代数

由 (U3)，
\[
(q\otimes1)q=(1\otimes q)q.
\]
令 \(B=U^*\)，并定义
\[
(ab)(u)=(a\otimes b)(q(u)).
\]
则此式恰是 \(B\) 的结合律。这里不要求 \(B\) 有单位，也不要求交换。

(UUz) 与 (zUU) 分别化为
\[
q(\chi_L)=\chi_L\otimes\chi_L,
\qquad
q(\chi_R)=\chi_R\otimes\chi_R.
\]
因此 \(\chi_L,\chi_R:B\to k\) 是乘法线性映射，允许零映射。二者是
**有序对**：左、右位置不能任意交换。

令一维 \(B\)-双模
\[
M={}_{\chi_L}k_{\chi_R}
\]
由
\[
b\cdot m=\chi_L(b)m,
\qquad
m\cdot b=m\chi_R(b)
\]
定义。

### 5.2 非幺 Hochschild 复形、unitization 与 Ext 约定

本文固定使用下列非幺复形：
\[
C^n_{\mathrm{nu}}(B,M)
:=\operatorname{Hom}_k(B^{\otimes n},M),
\qquad n\geq0,
\]
其微分为
\[
\begin{aligned}
(\delta f)(b_1,\ldots,b_{n+1})
={}&\chi_L(b_1)f(b_2,\ldots,b_{n+1})\\
&+\sum_{i=1}^{n}(-1)^i
f(b_1,\ldots,b_ib_{i+1},\ldots,b_{n+1})\\
&+(-1)^{n+1}f(b_1,\ldots,b_n)\chi_R(b_{n+1}).
\end{aligned}
\]
结合律和双模公理给出 \(\delta^2=0\)，不需要单位元。
记
\[
HH^n_{\mathrm{nu}}(B,M)
:=H^n(C^\bullet_{\mathrm{nu}}(B,M)).
\]

这个约定可以无歧义地化到有幺情形。定义**外部 unitization**
\[
B^+=k1\oplus B,
\qquad
(\lambda1+b)(\mu1+c)
=\lambda\mu1+\lambda c+\mu b+bc.
\]
每个乘法线性映射 \(\chi:B\to k\)（包括零映射）唯一延拓为有幺
character
\[
\widehat\chi(\lambda1+b)=\lambda+\chi(b).
\]
用 \(\widehat\chi_L,\widehat\chi_R\) 延拓左右作用后，\(M\) 是有幺
\(B^+\)-双模。因为 \(B^+/k1\cong B\)，限制到 augmentation ideal
给出逐链同构
\[
\overline C^\bullet(B^+,M)
\cong C^\bullet_{\mathrm{nu}}(B,M),
\]
左边是有幺代数 \(B^+\) 的 normalized Hochschild 复形。因此在域
\(k\) 上
\[
\boxed{
HH^n_{\mathrm{nu}}(B,M)
\cong HH^n(B^+,M)
\cong
\operatorname{Ext}^n_{(B^+)^e}(B^+,M).
}
\]
这里的 Ext 在有幺 \((B^+)^e\)-模范畴中计算。本文**不**把它含混
写成一般非幺代数上的 \(\operatorname{Ext}_{B^e}\)。即使 \(B\) 的
乘法偶然有单位，零 character 也给出非幺的 \(B\)-作用；此时仍必须
保留上面的外部 unitization 约定，不能直接套用 \(B\) 的有幺模 Ext。

通过有限维对偶
\(U^{\otimes n}\cong\operatorname{Hom}(B^{\otimes n},k)\)，并选定
系数线 \(M\) 的基后，三阶式为
\[
\begin{aligned}
\delta\tau
={}&\chi_L\otimes\tau
-(q\otimes1\otimes1)\tau
+(1\otimes q\otimes1)\tau\\
&-(1\otimes1\otimes q)\tau
+\tau\otimes\chi_R.
\end{aligned}
\]
而 (U4) 在代入 \(L=\chi_L,R=-\chi_R\) 后恰为
\[
\text{(U4)}=-\delta\tau=0.
\]
所以
\[
\boxed{\tau\in Z^3_{\mathrm{nu}}(B,{}_{\chi_L}k_{\chi_R}).}
\]

### 5.3 二次平移就是 Hochschild coboundary

先固定 \(P=1\)。在第 3 节的共轭约定
\(d'=\phi d\phi^{-1}\) 下，取
\[
\phi(z)=\gamma z+h,\qquad h\in U^{\otimes2},\quad\gamma\ne0.
\]
则
\[
\boxed{
\tau'=\gamma^{-1}(\tau+\delta h),
}
\]
其中
\[
\delta h
=\chi_L\otimes h-(q\otimes1)h+(1\otimes q)h-h\otimes\chi_R.
\]
因此 \(h\) 恰好消去三阶 coboundary，而 \(z\) 的独立标度还会把
Hochschild 类乘以任意非零标量。

**对偶换基的逆变方向。** 令 \(q'=P^{\otimes2}qP^{-1}\)，并分别记
\[
B_q=(U^\vee,m_q),
\qquad B_{q'}=(U^\vee,m_{q'}).
\]
由 \(q'P=(P\otimes P)q\)，映射
\[
\alpha=P^\vee:B_{q'}\longrightarrow B_q,
\qquad \alpha(\xi)=\xi\circ P
\]
是按所示方向的代数同构。一般的极小变换
\(u\mapsto Pu,\ z\mapsto\gamma z+h\) 满足
\[
\chi_L'=\chi_L\circ\alpha,
\qquad
\chi_R'=\chi_R\circ\alpha,
\qquad
[\tau']=\gamma^{-1}\alpha^*[\tau],
\]
其中
\[
(\alpha^*\tau)(\xi_1,\xi_2,\xi_3)
=\tau(\alpha\xi_1,\alpha\xi_2,\alpha\xi_3);
\]
张量坐标正是 \(\gamma^{-1}P^{\otimes3}\tau\)，其余项为
coboundary。若固定一个 \(B\) 代表并令
\[
g=\alpha^{-1}=(P^{-1})^\vee\in\operatorname{Aut}(B),
\]
则 \(\operatorname{Aut}(B)\times k^\times\) 的左作用可精确写为
\[
(g,\lambda)\cdot(\chi_L,\chi_R,[\tau])
=\left(
\chi_L\circ g^{-1},
\chi_R\circ g^{-1},
\left[\lambda\,\tau\circ(g^{-1})^{\otimes3}\right]
\right),
\qquad \lambda\in k^\times.
\]
在 DG 换基参数中 \(\lambda=\gamma^{-1}\)。这也解释了程序中为何同时
保存 coalgebra 矩阵 \(P\) 与 algebra 矩阵
\(g=(P^{-1})^\vee\)。

### 定理 5.4：一般域的极小结构分类

极小 DG 同构类与下列数据的同构类一一对应：
\[
\boxed{(B,\chi_L,\chi_R,[\tau])}
\]
其中

- \(B\) 是二维结合、不必有幺的 \(k\)-代数；
- \(\chi_L,\chi_R:B\to k\) 是有序的乘法线性映射；
- \([\tau]\in HH^3_{\mathrm{nu}}(B,{}_{\chi_L}k_{\chi_R})\)；
- 还要除以 \(B\) 的代数自同构，以及一维模/生成元 \(z\) 的
  \(k^\times\) 标度。

选定每个 \(B\) 的代表后，可写成轨道集
\[
\boxed{
\coprod_{[B]}
\left[
\coprod_{(\chi_L,\chi_R)\in\operatorname{Char}(B)^2}
HH^3_{\mathrm{nu}}(B,{}_{\chi_L}k_{\chi_R})
\right]
\Big/(\operatorname{Aut}(B)\times k^\times).
}
\]
这里 \(\operatorname{Aut}(B)\) 同时搬运 character 对和上同调类，
\(k^\times\) 只按非零标量作用于上同调类。对固定的
\((B,\chi_L,\chi_R)\)，在暂不除自同构时，上同调部分就是
\[
\{0\}\ \sqcup\
\mathbb P\!\left(HH^3_{\mathrm{nu}}(B,{}_{\chi_L}k_{\chi_R})\right).
\]

这是一条完整的**结构分类定理**，但不是每个域上的显式轨道表。后者还需：

1. 列出该域上的二维结合非幺代数；
2. 求各自的 characters 和自同构群；
3. 线性计算每个一维双模系数下的 \(HH^3_{\mathrm{nu}}\)；
4. 取稳定子在相应射影空间上的轨道。

---

## 6. 带标记的三维结合代数与受限 \(A_\infty\) 包装

给定 \((B,\chi_L,\chi_R)\)，令
\[
E_{\mathrm{alg}}=B\oplus ke,
\]
并定义
\[
(b+re)(c+se)=bc+
\bigl(\chi_L(b)s+r\chi_R(c)\bigr)e,
\qquad e^2=0.
\]
characters 的乘法性恰保证 \(E_{\mathrm{alg}}\) 结合。真正恢复有序左右
characters 的对象是带标记的 split square-zero extension
\[
\bigl(E_{\mathrm{alg}},ke,B\hookrightarrow E_{\mathrm{alg}}\bigr),
\]
而不是普通三维代数的未标记同构类。忘掉平方零理想或选定的 split
子代数后，不同的 \((B,\chi_L,\chi_R)\) 表示可能被合并。

三阶类可以精确包装为一个很受限的 \(A_\infty\) 结构。采用上同调约定
\(\deg m_n=2-n\)，并为避免位移记号歧义，直接规定总维数为三的分次
向量空间满足
\[
\mathcal E^0=B,\qquad
\mathcal E^{-1}=ke,\qquad
\mathcal E^i=0\quad(i\ne0,-1).
\]
令 \(m_1=0\)，令 \(m_2\) 为上面的 split extension 乘法；定义
\[
m_3|_{B^{\otimes3}}=\tau:B^{\otimes3}\longrightarrow\mathcal E^{-1},
\]
若任一输入在 \(\mathcal E^{-1}\) 中则令 \(m_3=0\)，并令所有 \(m_n=0\)
（\(n\geq4\)）。固定 Stasheff 约定
\[
\sum_{r+s+t=n}(-1)^{r+st}
m_{r+1+t}
\bigl(1^{\otimes r}\otimes m_s\otimes1^{\otimes t}\bigr)=0,
\]
张量复合使用 Koszul 符号。则 \(n=3\) 恒等式是 \(m_2\) 的结合律，
\(n=4\) 恒等式等价于 \(\delta\tau=0\)（两边只差整体负号）；
\(n=5\) 中唯一可能的 \(m_3\circ m_3\) 因内层值落在 \(\mathcal E^{-1}\)
而逐项为零，其余恒等式也逐项为零。

对与上述 Stasheff 恒等式兼容的 unsuspended \(A_\infty\)-morphism
约定，若 \(f_1=\operatorname{id}\)、\(f_n=0\)（\(n\geq3\)），则
arity-three 等式为
\[
\begin{aligned}
m_3'&+m_2(1\otimes f_2)-m_2(f_2\otimes1)\\
&=m_3+f_2(m_2\otimes1)-f_2(1\otimes m_2).
\end{aligned}
\]
所以二次 cochain \(h:B^{\otimes2}\to\mathcal E^{-1}\)（含
\(\mathcal E^{-1}\) 输入时取零）对应 \(f_2=-h\)，并且精确给出
\[
m_3'=m_3+\delta h.
\]
所有更高 morphism 恒等式由相同支撑条件和 \((ke)^2=0\) 逐项消失。
\(B\) 的代数同构和 \(e\) 的标度给出允许的 strict \(f_1\)。
因此 DG 分类对应的是这个**非幺、minimal、二项、带支撑条件**的
\(A_\infty\) 子问题及其 triangular 坐标变换。它不是任意三维
\(A_\infty\)-代数在任意 \(A_\infty\)-同构下的分类。

\(E_{\mathrm{alg}}\) 本身只提供底层的二元结构，**不记录**
\([\tau]\in HH^3_{\mathrm{nu}}(B,{}_{\chi_L}k_{\chi_R})\)。所以普通三维
结合代数分类最多提供带标记扩张的候选 strata；要恢复 DG 同构类，还必须
附加三阶非幺 Hochschild 类并考虑 \(e\) 的标度。

可用于下一阶段校准的已有文献：

- 二维复结合代数的 \(GL_2\) 模空间：
  <https://arxiv.org/abs/0903.5004v1>；
- 三维复结合代数及扩张 strata：
  <https://arxiv.org/abs/0807.3178v1>；
- 任意域上的低维幂零结合代数：
  <https://arxiv.org/abs/1009.5339v2>。

这些文献不能替代这里的有序 characters 与 \(HH^3_{\mathrm{nu}}\) 层，但可作为底层
二维/三维代数正规形的外部回归测试。

---

## 7. 特征二与非二特征的精确差别

### 7.1 特征二

因为 \(-1=1\)，统一公式
\[
dz=\tau+\chi_Lz-z\chi_R
\]
退化为
\[
\boxed{dz=\tau+\chi_Lz+z\chi_R.}
\]
Hochschild 微分中的所有交替符号也都成为加号：
\[
(\delta f)(b_1,\ldots,b_{n+1})
=\chi_L(b_1)f+\sum_i f(\ldots,b_ib_{i+1},\ldots)+f\chi_R.
\]
因此 \(\mathbb F_2\) 记号里的 \(a,b\) 正好分别是
\(\chi_L,\chi_R\)。此外 \(\mathbb F_2^\times=\{1\}\)，所以
\(z\) 的标度不再额外识别非零 Hochschild 向量；这正是有限枚举中可直接
保留每个 \(HH^3_{\mathrm{nu}}\) 向量的原因。

### 7.2 特征不等于二

必须保留
\[
dz=\tau+\chi_Lz-z\chi_R.
\]
若从原始系数 \(dz=\tau+Lz+zR\) 出发，则
\[
\chi_L=L,\qquad\chi_R=-R.
\]
错误地把 \(R\) 当成右 character 会同时破坏

- 条件 \(q(R)+R^2=0\) 的解释；
- (U4) 与标准 Hochschild \(\delta\) 的末项符号；
- 二次平移与 \(\delta h\) 的对应。

另外，只要 \(|k|>2\)，\(k^\times\) 会把同一直线上的非零
Hochschild 类识别；在高维 \(HH^3_{\mathrm{nu}}\) 中需要计算射影轨道，而不是简单数
向量。

### 7.3 不随特征变化的部分

非极小层的证明只使用自由词线性独立和非零标量可逆，所以在特征二、奇
特征以及非完美域上都给出同样的两类。会随域变化的是极小层：二维代数
本身可能出现分裂/非分裂形式，characters 的有理点和自同构群也可能变化。

---

## 8. 可复核计算

运行：

```powershell
python "D:\CS rival\CodexAIGC.DGFreeResearch\CodexAIGC.general_field_112\CodexAIGC.verify_general_field_112.py"
```

验证器做四件彼此可定位的检查：

1. 直接按带符号 Leibniz 规则展开 \(d^2x,d^2y,d^2z\)，并与第 2 节的
   坐标无关公式逐自由词比较；
2. 确认槽数为 \(12+12+29=53\)，并给全部方程的稳定 SHA256 摘要；
3. 把带符号展开模 2 后与无符号展开比较；
4. 核验 \(\text{(U4)}=-\delta_3\tau\)、二次平移为
   \(\delta_2h\)，以及 rank-one 正规形强迫 \(A=B=C=0\)。

该程序使用 SymPy 1.14；所有核心恒等式先在整数多项式环上检查，因而不是
只对若干随机域取样。

---

## 9. 下一阶段的可执行问题

1. **有限域表。** 对 \(\mathbb F_3,\mathbb F_4,\mathbb F_5\) 先枚举二维
   结合代数、ordered character pairs 和射影 \(HH^3_{\mathrm{nu}}\) 轨道，不要直接遍历
   \(q^{22}\) 个微分。
2. **一般域 forms。** 按二维代数的 radical/semisimple quotient 与分裂性
   分层，明确哪些复代数正规形在 \(k\) 上产生扭曲形式。
3. **三维扩张数据库。** 为每个
   \((B,\chi_L,\chi_R)\) 保存三维平方零扩张 \(E\)，但把 \([\tau]\)
   作为独立字段，防止把不同 DG 类错误合并。
4. **更高权重。** 对多个次数二生成元，\(k^\times\) 应升级为相应的
   \(GL(W_2)\)，Hochschild 类成为带系数空间的多分量轨道问题。

本文件不声称已经完成第 1--2 项的逐域正规形表；已完成并冻结的是任意域的
方程、群作用、非极小两类定理，以及极小层的完整结构性商描述。
