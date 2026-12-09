# Connected weighted DG tensor algebras: classification results and audits

## 0. Scope, conventions, and status labels

Sections 1--12 use the following baseline convention unless a section
explicitly resets the field or generator profile:

- \(k=\mathbb F_2\).
- \(A=T(V)=k\langle x,y,z\rangle\) is the connected, unital, associative tensor algebra with
  \[
  |x|=|y|=1,\qquad |z|=2.
  \]
- We use the cochain convention \(|d|=+1\).
- Morphisms and isomorphisms are degree-preserving unital DG algebra morphisms.
- Coproduct means the categorical coproduct in connected unital associative DG \(k\)-algebras, hence the free product amalgamated over \(k\).
- “Minimal” means that the differential of every free generator is decomposable, equivalently that the induced differential on \(Q(A)=A_+/(A_+)^2\) is zero.

Starting with Section 13, every theorem states its own base-field and profile
hypotheses.  In particular, the arbitrary-field and other-profile results in
Sections 13--33 are not restricted by the preceding \(\mathbb F_2\)
baseline.

The labels used below are:

- **Proved:** established by a direct algebraic argument in this note.
- **Computationally verified:** obtained by exhaustive finite enumeration and independently cross-checked, but not yet accompanied here by a Lean proof or a standalone proof certificate.
- **Open:** not established by the present work.

No classification assertion from Mao--Xie--Yang--Abla is used below.

## 1. General finite parameterization

Put
\[
U=kx\oplus ky,\qquad u_1=x,\quad u_2=y.
\]
Because \(-1=1\) in \(k\), the graded Leibniz rule is numerically
\[
d(ab)=d(a)b+a\,d(b).
\]
The grading and freeness give direct sums of word spaces
\[
A^2=U^{\otimes2}\oplus kz,
\]
\[
A^3=U^{\otimes3}\oplus Uz\oplus zU,
\]
and
\[
A^4=U^{\otimes4}\oplus U^{\otimes2}z\oplus UzU
\oplus zU^{\otimes2}\oplus kz^2.
\]

Consequently every degree-one derivation is uniquely determined by
\[
d(u_i)=\ell_i z+\sum_{a,b=1}^2c_i^{ab}u_au_b,
\]
\[
d(z)=\sum_{a,b,c=1}^2t^{abc}u_au_bu_c
+\sum_{a=1}^2\alpha_a u_a z
+\sum_{a=1}^2\beta_a z u_a.
\]
There are
\[
2+8+8+2+2=22
\]
binary parameters, hence \(2^{22}=4\,194\,304\) candidate derivations.

In invariant notation, write
\[
\ell\in U^\vee,\qquad q:U\to U^{\otimes2},\qquad
t\in U^{\otimes3},\qquad
a=\sum_i\alpha_i u_i,\quad b=\sum_i\beta_i u_i.
\]
Then
\[
d(u)=q(u)+\ell(u)z,\qquad d(z)=t+az+zb.
\]

**Status: Proved.**

## 2. The complete finite system for \(d^2=0\)

For a degree-one graded derivation, \(d^2\) is a degree-two derivation. In characteristic two, the two mixed terms in the expansion of \(d^2(ab)\) are equal and occur twice, hence cancel. It is therefore enough to check \(d^2\) on \(u_1,u_2,z\).

### 2.1 The 24 equations from \(d^2u_i=0\)

For \(i,a,b,c\in\{1,2\}\), the coefficient of \(u_a z\) is
\[
\boxed{\ell_i\alpha_a+\sum_qc_i^{aq}\ell_q=0}.
\]
The coefficient of \(z u_c\) is
\[
\boxed{\ell_i\beta_c+\sum_pc_i^{pc}\ell_p=0}.
\]
The coefficient of \(u_au_bu_c\) is
\[
\boxed{
\ell_i t^{abc}
+\sum_pc_i^{pc}c_p^{ab}
+\sum_qc_i^{aq}c_q^{bc}=0
}.
\]
Thus \(d^2u_1=d^2u_2=0\) contributes
\[
2(2+2+8)=24
\]
scalar equations.

### 2.2 The 29 equations from \(d^2z=0\)

The coefficient of \(z^2\) is
\[
\boxed{\sum_i\ell_i(\alpha_i+\beta_i)=0}.
\]
For \(a,b\in\{1,2\}\), the coefficient of \(zu_au_b\) is
\[
\boxed{
\sum_i\ell_i t^{iab}
+\sum_i\beta_i c_i^{ab}
+\beta_a\beta_b=0
}.
\]
The coefficient of \(u_azu_b\) is
\[
\boxed{\sum_i\ell_i t^{aib}=0}.
\]
The coefficient of \(u_au_bz\) is
\[
\boxed{
\sum_i\ell_i t^{abi}
+\sum_i\alpha_i c_i^{ab}
+\alpha_a\alpha_b=0
}.
\]
Finally, for \(a,b,c,d\in\{1,2\}\), the coefficient of \(u_au_bu_cu_d\) is
\[
\boxed{
\sum_i c_i^{ab}t^{icd}
+\sum_j c_j^{bc}t^{ajd}
+\sum_k c_k^{cd}t^{abk}
+\alpha_a t^{bcd}
+\beta_d t^{abc}=0
}.
\]
This contributes
\[
1+4+4+4+16=29
\]
equations. Altogether there are \(24+29=53\) coefficient equations. They are not asserted to be algebraically independent.

**Status: Proved.** The displayed formulas were also checked against direct word-by-word Leibniz expansion and against the independent enumerator's basis-slot implementation.

## 3. The full graded automorphism group and its action

### 3.1 Automorphism normal form

Every degree-preserving graded algebra automorphism is uniquely of the form
\[
\phi_{P,h}(u)=Pu,\qquad \phi_{P,h}(z)=z+h,
\]
where
\[
P\in GL(U)=GL_2(\mathbb F_2),\qquad h\in U^{\otimes2}.
\]

Indeed, degree one forces \(\phi(U)\subset U\). On the indecomposable quotient
\[
Q(A)=A_+/(A_+)^2,
\]
the map in degree one must be invertible, giving \(P\), and the coefficient of \(z\) in \(\phi(z)\) must be nonzero. Since \(\mathbb F_2^\times=\{1\}\), this coefficient is exactly one. The remaining degree-two term is arbitrary \(h\in U^{\otimes2}\). Conversely such a triangular map is invertible.

Thus
\[
G\cong(U^{\otimes2},+)\rtimes GL_2(\mathbb F_2),
\qquad |G|=16\cdot6=96.
\]
If multiplication means composition with the right-hand factor applied first, then
\[
(P,h)(Q,k)=\bigl(PQ,\ h+P^{\otimes2}k\bigr).
\]

### 3.2 Conjugation action on differential data

Set
\[
d'=\phi_{P,h}d\phi_{P,h}^{-1}.
\]
Then
\[
\boxed{\ell'=\ell P^{-1}},
\]
\[
\boxed{q'=P^{\otimes2}qP^{-1}+h\ell'},
\qquad (h\ell')(u)=\ell'(u)h,
\]
\[
\boxed{a'=Pa+(\operatorname{id}\otimes\ell')h},
\]
\[
\boxed{b'=Pb+(\ell'\otimes\operatorname{id})h},
\]
and
\[
\boxed{
t'=P^{\otimes3}t+(Pa)\otimes h+h\otimes(Pb)+\delta_{q'}h
},
\]
where
\[
\delta_{q'}h=(q'\otimes\operatorname{id}+\operatorname{id}\otimes q')h.
\]
For example,
\[
(\operatorname{id}\otimes\ell')h
=\sum_{i,j}h^{ij}\ell'_j u_i,
\qquad
(\ell'\otimes\operatorname{id})h
=\sum_{i,j}\ell'_i h^{ij}u_j.
\]

The last three formulas follow by expanding
\[
d'(z+h)=\phi_{P,h}(dz).
\]
In characteristic two, moving \(d'h\) to the other side again adds it.

Let \(\mathcal Z\subset\mathbb F_2^{22}\) be the solution set of the 53 equations. Conjugation preserves \(\mathcal Z\), and
\[
\boxed{
\{\text{DG isomorphism classes of the fixed weighted free algebra}\}
=\mathcal Z/G.
}
\]
One direction is immediate from conjugation. Conversely any DG isomorphism has one of the forms just proved, so its source and target differentials differ by this action.

**Status: Proved.**

## 4. Minimal versus rank-one indecomposable differential

The induced differential on indecomposables is
\[
\bar d:Q(A)\to Q(A),\qquad
\bar d(u)=\ell(u)z,\qquad \bar d(z)=0.
\]
It has rank at most one. Therefore the invariant stratification is

- \(\ell=0\): the minimal stratum;
- \(\ell\ne0\): the rank-one stratum.

The rank is invariant because \(\ell'=\ell P^{-1}\).

**Status: Proved.**

## 5. Complete classification of the rank-one stratum

### Theorem 5.1

If \(\ell\ne0\), there are exactly two DG isomorphism classes. They have normal forms
\[
dv=z,\qquad dz=0,\qquad dw=0,
\]
and
\[
dv=z,\qquad dz=0,\qquad dw=w^2,
\]
where \(v,w\) are degree-one generators.

### Proof

Choose a basis \(v,w\) of \(U\) such that
\[
\ell(v)=1,\qquad \ell(w)=0.
\]
Write
\[
dv=z+Q,\qquad Q\in U^{\otimes2}.
\]
The triangular generator change
\[
z'=z+Q
\]
is a graded algebra automorphism. In the new generators,
\[
dv=z',\qquad dz'=d^2v=0.
\]
Now write
\[
dw=Av^2+Bvw+Cwv+Dw^2.
\]
Using the unsigned Leibniz rule in \(\mathbb F_2\),
\[
\begin{aligned}
d^2w={}&A(z'v+vz')
+B(z'w+v\,dw)\\
&+C((dw)v+wz')
+D((dw)w+w\,dw).
\end{aligned}
\]
The four free words
\[
z'v,\quad vz',\quad z'w,\quad wz'
\]
are distinct. Their coefficients force
\[
A=B=C=0.
\]
Thus
\[
dw=Dw^2,\qquad D\in\mathbb F_2.
\]
Conversely
\[
d(w^2)=Dw^3+Dw^3=0,
\]
so both \(D=0\) and \(D=1\) occur.

To distinguish them, any isomorphism between two such normal forms must preserve the nonzero covector \(\ell\), hence preserve \(\ker\ell=kw\). Since \(\mathbb F_2^\times=\{1\}\), it fixes \(w\). The triangular part changes the quadratic differential only in the direction on which \(\ell\) is nonzero; it cannot change the coefficient of \(w^2\) in \(dw\). Therefore \(D=0\) and \(D=1\) are not isomorphic.

Moreover
\[
A_D\cong
\bigl(T(v,z),dv=z,dz=0\bigr)
*_k
\bigl(T(w),dw=Dw^2\bigr).
\]
Thus the rank-one indecomposable complex contains an explicit contractible generator pair, even though “rank-one stratum” itself refers only to the rank of \(\bar d\).

Each normal form has stabilizer of order two in \(G\), so each orbit has size \(48\). The rank-one stratum therefore contains \(96\) parameter points and exactly two orbits.

**Status: Proved**, including the two normal forms and their non-isomorphism. The orbit sizes were also independently enumerated.

## 6. Complete Hochschild classification of the minimal stratum

Assume henceforth \(\ell=0\). Then
\[
du=q(u),\qquad dz=t+az+zb.
\]

### 6.1 Square-zero identities

For \(u\in U\),
\[
d^2u=(q\otimes1+1\otimes q)q(u).
\]
Therefore
\[
\boxed{(q\otimes1)q=(1\otimes q)q.}
\]

For \(z\), direct expansion gives
\[
\begin{aligned}
d^2z
={}&d(t)+d(a)z+a\,d(z)+d(z)b+z\,d(b)\\
={}&(q(a)+a\otimes a)z
+z(q(b)+b\otimes b)\\
&+\delta_qt+a\otimes t+t\otimes b.
\end{aligned}
\]
The two copies of the middle word \(azb\) cancel in characteristic two. Consequently
\[
\boxed{q(a)=a\otimes a,\qquad q(b)=b\otimes b,}
\]
and
\[
\boxed{
D_3(t):=a\otimes t
+(q\otimes1\otimes1+1\otimes q\otimes1+1\otimes1\otimes q)t
+t\otimes b=0.
}
\]

For \(w\in U^{\otimes n}\), define
\[
D_n(w)=a\otimes w+
\sum_{i=1}^n
(1^{\otimes(i-1)}\otimes q\otimes1^{\otimes(n-i)})(w)
+w\otimes b.
\]
Coassociativity of \(q\) and the identities \(q(a)=a^2\), \(q(b)=b^2\) imply by direct cancellation that
\[
D_{n+1}D_n=0.
\]

### 6.2 The dual two-dimensional algebra and the character directions

Let
\[
B=U^\vee.
\]
Define
\[
(\xi\eta)(u)=(\xi\otimes\eta)(q(u)).
\]
Then \(B\) is a two-dimensional associative algebra, not required to have a unit. Indeed,
\[
((\xi\eta)\theta)(u)
=(\xi\otimes\eta\otimes\theta)((q\otimes1)q(u)),
\]
whereas
\[
(\xi(\eta\theta))(u)
=(\xi\otimes\eta\otimes\theta)((1\otimes q)q(u)).
\]

Define
\[
\chi_L(\xi)=\xi(a),\qquad \chi_R(\xi)=\xi(b).
\]
Then
\[
\chi_L(\xi\eta)
=(\xi\otimes\eta)q(a)
=\chi_L(\xi)\chi_L(\eta),
\]
and similarly for \(\chi_R\). Hence these are multiplicative linear maps \(B\to k\). They need not be unital; in particular the zero character is permitted.

The placement in
\[
dz=t+az+zb
\]
fixes the directions. If \(M=ke\), define
\[
\xi\cdot e=\chi_L(\xi)e,
\qquad
e\cdot\xi=\chi_R(\xi)e.
\]
Thus \(a\) gives the left character and \(b\) gives the right character. Denote this bimodule by
\[
M={}_{\chi_L}k_{\chi_R}.
\]

### 6.3 The exact nonunital Hochschild convention

For the possibly nonunital algebra \(B\), define the cochain complex used
throughout this classification by
\[
C^n_{\mathrm{nu}}(B,M)
:=\operatorname{Hom}_k(B^{\otimes n},M),
\qquad n\geq 0,
\]
with the usual Hochschild coboundary.  In characteristic two it is
\[
\begin{aligned}
(\delta f)(\xi_1,\ldots,\xi_{n+1})
={}&\chi_L(\xi_1)f(\xi_2,\ldots,\xi_{n+1})\\
&+\sum_{i=1}^n
f(\xi_1,\ldots,\xi_i\xi_{i+1},\ldots,\xi_{n+1})\\
&+f(\xi_1,\ldots,\xi_n)\chi_R(\xi_{n+1}).
\end{aligned}
\]
All ordinary alternating signs have become plus signs in \(\mathbb F_2\). Evaluation on pure tensors shows term by term that
\[
\delta\quad\text{corresponds exactly to}\quad D_n.
\]
We write
\[
HH^n_{\mathrm{nu}}(B,M):=H^n(C^\bullet_{\mathrm{nu}}(B,M)).
\]

This convention has a precise unital interpretation.  Let the **external
unitization** be
\[
B^+=k1\oplus B,
\qquad
(\lambda1+b)(\mu1+c)
=\lambda\mu1+\lambda c+\mu b+bc.
\]
Each multiplicative linear map \(\chi:B\to k\), including \(\chi=0\),
extends to the unital character
\[
\widehat\chi(\lambda1+b)=\lambda+\chi(b).
\]
Using \(\widehat\chi_L,\widehat\chi_R\), the line \(M\) becomes a unital
\(B^+\)-bimodule.  Since \(B^+/k1\cong B\), restriction to the augmentation
ideal gives an isomorphism of cochain complexes
\[
\overline C^\bullet(B^+,M)
\cong C^\bullet_{\mathrm{nu}}(B,M),
\]
where the left side is the normalized Hochschild complex of the unital
algebra \(B^+\).  Consequently, over the field \(k\),
\[
\boxed{
HH^n_{\mathrm{nu}}(B,M)
\cong HH^n(B^+,M)
\cong
\operatorname{Ext}^n_{(B^+)^e}(B^+,M).
}
\]
The Ext group here is taken in the category of unital \((B^+)^e\)-modules.
No identification with \(\operatorname{Ext}_{B^e}\) is being asserted for a
general nonunital \(B\).  Even when the multiplication on \(B\) happens to
have an identity, a zero character gives a nonunital \(B\)-action on \(M\),
so the displayed unitization convention must not be silently replaced by
the ordinary unital-module convention for \(B\).

After choosing the basis vector \(e\in M\), finite-dimensional duality gives
\[
U^{\otimes n}\cong
\operatorname{Hom}_k(B^{\otimes n},M),
\qquad
w\longmapsto\bigl((\xi_i)\mapsto
(\xi_1\otimes\cdots\otimes\xi_n)(w)e\bigr).
\]
It follows that
\[
d^2z=0
\quad\Longleftrightarrow\quad
t\in Z^3_{\mathrm{nu}}(B,{}_{\chi_L}k_{\chi_R}).
\]

### 6.4 Quadratic translation is exactly a Hochschild coboundary

Fix \(q,a,b\) and let
\[
\phi_h(u)=u,\qquad \phi_h(z)=z+h,\qquad h\in U^{\otimes2}.
\]
Since \(\ell=0\), conjugation leaves \(q,a,b\) unchanged and gives
\[
t'=t+D_2(h).
\]
Under the preceding duality,
\[
t'=t+\delta h.
\]
Therefore the orbits of all quadratic translations, for fixed \((B,\chi_L,\chi_R)\), are precisely
\[
HH^3_{\mathrm{nu}}(B,{}_{\chi_L}k_{\chi_R}).
\]

### 6.5 The global \(GL_2/\operatorname{Aut}(B)\) quotient

For \(P\in GL(U)\), the minimal action is
\[
q'=P^{\otimes2}qP^{-1},\qquad
a'=Pa,\qquad b'=Pb,
\]
\[
t'=P^{\otimes3}t+D_2'(h).
\]
Write \(B_q=(U^\vee,m_q)\) and \(B_{q'}=(U^\vee,m_{q'})\).  The identity
\[
q'P=(P\otimes P)q
\]
says that \(P:(U,q)\to(U,q')\) is a coalgebra isomorphism.  Define the
contravariant dual map
\[
\alpha=P^\vee:B_{q'}\longrightarrow B_q,
\qquad
\alpha(\xi)=\xi\circ P.
\]
Then \(\alpha\) is an algebra isomorphism in the displayed direction, and
the transformed data satisfy
\[
\chi_L'=\chi_L\circ\alpha,
\qquad
\chi_R'=\chi_R\circ\alpha,
\qquad
[t']=\alpha^*[t],
\]
where
\[
(\alpha^*t)(\xi_1,\xi_2,\xi_3)
=t(\alpha\xi_1,\alpha\xi_2,\alpha\xi_3)
\]
is represented by \(P^{\otimes3}t\); the omitted term in \(t'\) is the
coboundary \(D_2'(h)\).  Thus both algebra duality and cochain transport are
contravariant, and the two reversals must not be conflated.

For a fixed representative \(q'=q\), it is often preferable to use the
ordinary algebra automorphism
\[
g=\alpha^{-1}=(P^{-1})^\vee\in\operatorname{Aut}(B_q).
\]
With this notation the corresponding left action is exactly
\[
g\cdot(\chi_L,\chi_R,[t])
=\bigl(\chi_L\circ g^{-1},\chi_R\circ g^{-1},
[t\circ(g^{-1})^{\otimes3}]\bigr).
\]

Conversely, suppose two quadruples are isomorphic: an algebra isomorphism transports \((\chi_L,\chi_R)\) to \((\chi_L',\chi_R')\), and the transported Hochschild classes agree. Dualizing the algebra isomorphism produces a suitable \(P\), and equality of the classes produces an \(h\in U^{\otimes2}\) with
\[
t'=P^{\otimes3}t+D_2'(h).
\]
Then \(\phi_{P,h}\) is a DG isomorphism. This proves both completeness and absence of extra repetitions.

### Theorem 6.6: Minimal classification

Minimal DG isomorphism classes of the fixed weighted free algebra are in bijection with isomorphism classes of data
\[
\boxed{
(B,\chi_L,\chi_R,[t]),
}
\]
where

- \(B\) is a two-dimensional associative, not-necessarily-unital \(\mathbb F_2\)-algebra;
- \(\chi_L,\chi_R:B\to\mathbb F_2\) are multiplicative linear maps, in an ordered pair;
- \([t]\in HH^3_{\mathrm{nu}}(B,{}_{\chi_L}\mathbb F_2{}_{\chi_R})\).

Equivalently, after choosing one representative of every algebra isomorphism class, the classification set is
\[
\boxed{
\coprod_{[B]}
\left(
\coprod_{(\chi_L,\chi_R)\in\operatorname{Char}(B)^2}
  HH^3_{\mathrm{nu}}(B,{}_{\chi_L}\mathbb F_2{}_{\chi_R})
\right)\Big/\operatorname{Aut}(B).
}
\]
Here \(\operatorname{Aut}(B)\) acts simultaneously on the ordered characters and on the corresponding Hochschild groups by transport of structure.

**Status: Proved.**

## 7. A split three-dimensional algebra and the precise graded \(A_\infty\) package

From \((B,\chi_L,\chi_R)\), form the split square-zero extension
\[
E_{\mathrm{alg}}=B\oplus ke
\]
with
\[
(\xi+re)(\eta+se)
=\xi\eta+
\bigl(\chi_L(\xi)s+r\chi_R(\eta)\bigr)e,
\qquad e^2=0.
\]
The two character identities are exactly what is needed for associativity.
The object which recovers the ordered characters is the **marked split
extension**
\[
(E_{\mathrm{alg}},ke,B\hookrightarrow E_{\mathrm{alg}}),
\]
not merely the unmarked isomorphism class of the ordinary three-dimensional
algebra.  Forgetting the marked ideal or the chosen split copy of \(B\) can
identify different presentations.

There is also a precise \(A_\infty\) interpretation.  Use the Keller
unsuspended cohomological convention \(\deg m_n=2-n\), and avoid
shift-notation ambiguity by declaring
\[
\mathcal E^0=B,\qquad
\mathcal E^{-1}=ke,\qquad
\mathcal E^i=0\quad(i\ne0,-1).
\]
Work in the minimal, uncurved, nonunital category, so
\(m_0=m_1=0\).  Let \(m_2\) be the multiplication above, define
\[
m_3|_{B^{\otimes3}}=t:B^{\otimes3}\longrightarrow \mathcal E^{-1},
\]
set \(m_3=0\) whenever at least one input lies in \(\mathcal E^{-1}\), and
set \(m_n=0\) for \(n\geq4\).  These support conditions are forced by the
grading and minimality: the otherwise degree-allowed map
\(m_1:\mathcal E^{-1}\to\mathcal E^0\) is precisely what minimality excludes.
With the Stasheff convention
\[
\sum_{r+s+t=n}(-1)^{r+st}
m_{r+1+t}(1^{\otimes r}\otimes m_s\otimes1^{\otimes t})=0,
\]
with the Koszul rule for tensor products of graded maps,
the \(n=3\) identity is associativity of \(m_2\), and the left side of the
\(n=4\) identity is exactly \(-\delta t\).
The only possible \(n=5\) terms are \(m_3\circ m_3\); they vanish because
the inner value lies in \(\mathcal E^{-1}\), on which the outer \(m_3\) is defined to
vanish.  All remaining identities are zero term by term.

For the compatible unsuspended morphism convention,
\(\deg F_n=1-n\).  Degree preservation forces every \(A_\infty\)
isomorphism between such objects to have only \(F_1\) and
\(F_2:B^{\otimes2}\to ke'\) possibly nonzero.  If
\[
F:(\mathcal E_t,m)\longrightarrow(\mathcal E'_{t'},m'),
\qquad F_1|_B=\phi,\qquad F_1(e)=\gamma e',\qquad F_2=h,
\]
then the arity-two equation says that \(\phi:B\to B'\) is an algebra
isomorphism and transports the ordered character pair.  The arity-three
equation gives the exact transformation law
\[
\boxed{
t'\circ\phi^{\otimes3}=\gamma t-\delta h.
}
\]
All higher equations vanish by support and \((ke)^2=0\); the inverse also
has only its first and second components nonzero.  Thus these are all
degree-preserving \(A_\infty\) isomorphisms, not an ad hoc triangular
subclass, and their quotient agrees with the minimal DG-isomorphism quotient.

This is a nonunital, minimal, uncurved, two-term, total-dimension-three
\(A_\infty\) classification for the fixed graded dimension
\(2t^0+t^{-1}\).  It is **not** a classification of other gradings or
nonminimal arbitrary three-dimensional \(A_\infty\)-algebras.  The ordinary
algebra \(E_{\mathrm{alg}}\) alone does not determine the DG class; the class
\([t]\in HH^3_{\mathrm{nu}}(B,M)\) must also be retained.

**Status: Proved in the full degree-preserving \(A_\infty\)-isomorphism
groupoid for this fixed minimal graded dimension.**

## 8. Audit warning: the natural transpose need not be commutative

On \(T(x,y)\), with both generators in degree one, define
\[
dx=x^2,\qquad dy=xy.
\]
Then
\[
d^2x=x^3+x^3=0,
\qquad
d^2y=x^2y+x^2y=0.
\]
Thus this is a valid minimal DG free algebra over \(\mathbb F_2\).

Let \(e=x^\vee\), \(f=y^\vee\). The multiplication obtained by directly transposing the quadratic differential is
\[
e^2=e,\qquad ef=f,\qquad fe=0,\qquad f^2=0.
\]
It is associative; for example it is isomorphic to
\[
\operatorname{span}_{\mathbb F_2}\{E_{11},E_{12}\}
\]
inside the \(2\times2\) matrix algebra. It is not commutative because
\[
ef=f\ne0=fe.
\]

Therefore the directly transposed coalgebra map \(q^\vee\) is automatically associative but is not automatically commutative. If a corrected standard-graded classification uses commutative nonunital algebras, its commutative algebra cannot be silently identified with this natural transpose without an additional construction and proof. This example does not rule out a different classification-level correspondence; it rules out the naive transpose-as-commutative interpretation.

**Status: Proved counterexample.**

## 9. DG free product/coproduct and the classification-side operation

Work in the category of connected unital associative DG \(k\)-algebras with degree-zero unital morphisms. Its coproduct is the free product amalgamated over \(k\). For free DG algebras,
\[
(T(V),d_V)*_k(T(W),d_W)
\cong(T(V\oplus W),d),
\]
where \(d\) restricts to \(d_V\) and \(d_W\).

Consequently:

- indecomposable generator profiles add;
- the induced linear differential is \(\bar d_V\oplus\bar d_W\), so ranks add;
- minimal objects are closed under coproduct;
- over all finite generator profiles, isomorphism classes carry the well-defined operation
  \[
  [A]\boxplus[C]=[A*_kC].
  \]
  It is associative and commutative on isomorphism classes, with unit \([k]\), because coproduct is associative and symmetric up to canonical isomorphism.

### 9.1 Standard degree-one layer

Let
\[
A_i=(T(U_i),q_i).
\]
Then
\[
A_1*_kA_2=T(U_1\oplus U_2),
\qquad q=q_1\oplus q_2,
\]
with no mixed structure constants. If \(B_i=U_i^\vee\) carries the directly transposed multiplication, then
\[
(U_1\oplus U_2)^\vee\cong B_1\times B_2
\]
and
\[
(b_1,b_2)(c_1,c_2)=(b_1c_1,b_2c_2).
\]
This is the categorical direct product of finite-dimensional nonunital associative algebras. For a finite pair its underlying vector space is also the direct sum \(B_1\oplus B_2\), but the algebraic universal-property name is product, not coproduct. On any commutative subcategory the same construction is the direct product of commutative nonunital algebras.

Finite-dimensional associative algebras (units are not required) have unique
decompositions into directly indecomposable ideals, up to order and algebra
isomorphism.  Transporting this theorem through finite duality shows that the
standard degree-one DG-isomorphism monoid is the free commutative monoid on
its coproduct-indecomposable classes.  In this standard layer,
Krull--Schmidt uniqueness and cancellation therefore hold over every field.

### 9.2 Weighted profiles

For a general profile with degree-one indecomposables \(U\) and degree-two indecomposables \(Z\), the coproduct uses
\[
U=U_1\oplus U_2,\qquad Z=Z_1\oplus Z_2
\]
and embeds every structure map block-diagonally, with all mixed words initially zero. One must then take the orbit under the full automorphism group of the larger profile; this group may mix equal-degree generators and add general triangular maps \(Z\to U^{\otimes2}\).

In the higher-algebra interpretation, the classification-side operation is the orthogonal direct sum with all mixed higher operations zero.

The fixed \((1,1,2)\) type is not closed under coproduct: the coproduct of two such objects has four degree-one and two degree-two indecomposable generators. Therefore the 80-element fixed-type orbit set has no internal binary coproduct operation. The correct commutative monoid lives on the disjoint union over all generator profiles.

No Krull--Schmidt or cancellation theorem is presently proved for the full
weighted monoid.  This does not weaken the preceding theorem for its standard
all-degree-one submonoid.

**Status: Proved**, except for any prospective uniqueness-of-factorization assertion, which remains open.

The finite `F_2` search has now been extended beyond `(1,1,2)` and
`(1,2,2)`.  Seven additional targets give:

| profile | square-zero points | strict DG orbits | decomposable | indecomposable |
|---|---:|---:|---:|---:|
| `(1,3)` | 8 | 6 | 2 | 4 |
| `(2,3)` | 3 | 3 | 1 | 2 |
| `(2,2,3)` | 19 | 7 | 3 | 4 |
| `(2,3,3)` | 7 | 3 | 3 | 0 |
| `(1,3,3)` | 116 | 17 | 6 | 11 |
| `(1,2,3)` | 168 | 45 | 15 | 30 |
| `(2,3,3,3)` | 15 | 3 | 3 | 0 |

Every recursive atomic-factor multiset in these seven closed windows is
unambiguous.  Across 57 stabilization maps with a fixed nonempty common
factor, no cancellation counterexample occurs.  Both assertions are exact
finite-window computations with two independent implementations; neither is
promoted to a general weighted theorem.  Full equations, Burnside data,
stabilizers, and replay checks are in `CodexAIGC.f2_next_coproduct_search/`.

## 10. Exhaustive finite counts

Two independent enumeration implementations agree on the following values:
\[
\#\{d:d^2=0\}=1096.
\]

| Stratum | Raw square-zero parameters | DG isomorphism orbits |
|---|---:|---:|
| Minimal \(\ell=0\) | 1000 | 78 |
| Rank one \(\ell\ne0\) | 96 | 2 |
| Total | 1096 | 80 |

The minimal orbit-size histogram is
\[
1^{\times2},\quad
2^{\times1},\quad
3^{\times14},\quad
6^{\times35},\quad
12^{\times8},\quad
24^{\times9},\quad
48^{\times9}.
\]
Its weighted sum is \(1000\).

There are 28 based coassociative maps \(q:U\to U^{\otimes2}\), forming 8 \(GL_2(\mathbb F_2)\)-orbits. Of these, 22 are cocommutative and form 6 orbits.

**Status: Computationally verified.** The counts have independent implementations and full action-closure checks, but should eventually be accompanied by a compact certificate or Lean finite-decision theorem.

### 10.1 Further finite fields for profile `(1,1,2)`

The signed general-field theorem has now been specialized exactly to three odd
finite fields:

| field | all square-zero points | all strict DG classes | minimal points/classes | nonminimal points/classes |
|---|---:|---:|---:|---:|
| `F_3` | 19,809 | 190 | 17,865 / 188 | 1,944 / 2 |
| `F_5` | 807,025 | 905 | 732,025 / 903 | 75,000 / 2 |
| `F_7` | 9,857,281 | 3,003 | 9,050,545 / 3,001 | 806,736 / 2 |

For `F_5`, the `5^8=390,625` based products contain 793 associative
nonunital products in 8 `GL_2(F_5)` orbits.  The eight minimal block
contributions are

```text
877, 5, 2, 4, 4, 5, 5, 1
```

and sum to 903.  All 732,025 legal minimal points were independently closed
under generators of the full 1,200,000-element graded automorphism group;
the resulting 903 direct orbits meet the block/actual-nonunital-`HH^3`
representatives bijectively.  A separate Burnside computation for the zero
product block gives `1,683,840 / 1,920 = 877`.  The two nonminimal orbits have
sizes 15,000 and 60,000.

**Status: Computationally verified by three exact routes.**  No literal
`5^22` scan was used; the proved structural equations first cut out the legal
locus.  Frozen data and replay checks are in
`CodexAIGC.f5_minimal_classification/`.

For `F_7`, the `7^8=5,764,801` based products contain 2,833 associative
products in 8 `GL_2(F_7)` orbits.  The eight minimal block contributions are

```text
2975, 5, 2, 4, 4, 5, 5, 1
```

and sum to 3,001.  The zero-product block was checked by the full
`GL_2(F_7) x F_7^times` Burnside sum
`35,985,600 / 12,096 = 2,975`; two independent implementations also scan all
`7^8` based products and reconstruct every nonzero block from ordered
characters and actual nonunital `HH^3`.  The two nonminimal orbits have sizes
115,248 and 691,488.  The package deliberately replaces a memory-intensive
closure of all 9,050,545 legal minimal raw points by the proved structure
quotient and exact blockwise orbit certificates.

**Status: Computationally verified by three exact routes.**  Frozen data and
replay checks are in `CodexAIGC.f7_minimal_classification/`.

## 11. Result ledger and suggested Lean priorities

| Result | Status | Importance / relevance | Estimated Lean difficulty |
|---|---|---:|---:|
| 22-bit parameterization and all 53 free-word equations | Lean-verified over `F_2` | 5/5 | completed finite-coordinate theorem |
| Arbitrary-letter signed word/polynomial derivation over an explicit arbitrary coefficient ring | Lean-verified (R050/R056) | 5/5 | raw propagation plus explicit coefficient quotient and universal property completed; standard Mathlib/category comparison remains |
| Full 96-element automorphism group and orbit criterion | Proved | 5/5 | 3/5 |
| Rank-one stratum has exactly two normal forms | Proved | 5/5 | 2/5 |
| Adapted-basis and degree-two translation step in rank-one normalization | Lean-verified over `F_2` | 5/5 | completed finite-coordinate gate |
| Minimal \((B,\chi_L,\chi_R,HH^3_{\mathrm{nu}})\) classification | Proved | 5/5 | 4/5 |
| Three-dimensional square-zero extension plus \(m_3\) | Proved explicitly | 4/5 | 4/5 |
| Coproduct/block-sum and standard dual product | Proved | 4/5 | 2/5 |
| Arbitrary finite weighted-profile quadratic-locus/triangular-group reduction | Proved | 5/5 | 4/5 |
| Counts \(1096\) and \(80\) | Computationally verified | 4/5 | 3/5 |

Seven Mathlib-free Lean sources now certify the standard noncommutative-dual
counterexample, both rank-one finite-coordinate gates, all 53 free-word
coefficient slots, and propagation of generator-square-zero to every word
and finite sparse polynomial.  R044 adds two sources over \(\mathbf F_2\):
one constructs the derivation for an arbitrary letter type and arbitrary
finite sparse generator values, proving existence, uniqueness, word and
coefficientwise polynomial Leibniz, the second-Leibniz cancellation, and
generator-to-all-polynomial square-zero; the other proves exact
specialization to the frozen three-letter 53-slot implementation.

R050 extends the raw sparse-word theorem to an explicit arbitrary commutative
coefficient-ring interface with odd Koszul signs and Boolean parity (including
the supplied `natParity` bridge from natural degrees).  R056 then forms the
coefficientwise quotient, proves well-defined noncommutative ring operations
and an explicit universal property into every `NCAlgebra`, descends the odd
derivation, and proves generatorwise-to-global square-zero on the quotient.
What remains is comparison with a standard Lean algebra hierarchy and full
integer grading, induced DG morphisms and ambient conjugation, a DG category
and coproduct object, and the finite 80-orbit certificate.

## 12. Open questions

1. Package the now-complete rank-two, rank-one, rank-zero, and nonzero-block
   normal forms into one machine-readable separator for all 80 `F_2` classes;
   this is an interface/consolidation task rather than a missing classification.
2. R052 corrects the full-DG group to include quadratic translations, retains
   the effective small-characteristic stabilizer tables, and identifies the
   relative noncentral (BN)-gerbe.  R053 settles invariant and good/adequate
   boundaries.  R058 proves arbitrary-algebraic-space categorical quotient to
   a point, excludes every algebraic-space coarse target, and rules out a
   semistable/unstable two-point gluing.  Q005 now asks for the explicit
   imperfect-characteristic-three `Aut(S_1)`, fppf cocycles and torsor/orbit
   sets, possible nonneutral gerbes, and coproduct compatibility.
3. Determine whether weighted free-product cancellation or Krull--Schmidt
   extends beyond the standard layer, the linearizable submonoid, the
   generator-separated families, all complete fixed-\((m,n)\) three-layer
   families \(\{m,nm-1,nm\}\) with \(m\ge2,n\ge2\), and the completed
   finite `F_2` windows, including R054's 83-profile general-support window
   and R055's exact 27-bit `(2,2,2,5)` census.  The latter is already an R045
   support-theorem instance, not a new general cancellation theorem.
4. Refine the general weighted quadratic-locus/triangular-group reduction to
   useful classical or higher-algebra normal forms for broader profiles.
5. Formulate the general result as an equivalence of moduli groupoids of
   weighted DG tensor algebras and finite-dimensional graded higher-algebra
   data.
6. Compare R056's explicit quotient/universal-property object with standard
   Lean `FreeAlgebra`/`TensorAlgebra`, `RingHom`/`AlgHom`, and category
   interfaces; formalize the DG category, coproduct, and ambient conjugation;
   integrate full integer grading; and add the finite 80-orbit certificate.
7. Continue the source-level dependency audit beyond the completed 20-page
   audit of arXiv:1711.01156v1 and the version-pinned binary-cubic packet.
   Read the downloaded 1612.04801v5 and 1910.08455v4 papers, obtain Anick 1985
   from a legitimate full-text source, and retain its theorem content as an
   unverified secondary lead until the original is read.

## 13. General finite weighted-profile orbit theorem

Let `V=\bigoplus_{n=1}^N V_n`, `m_n=\dim V_n`, and `A=T(V)` over an
arbitrary field.  Put `a_r=\dim A_r`, with `a_0=1` and `m_r=0` outside
the profile.  Splitting a nonempty free word at its first letter gives

\[
\boxed{a_r=\sum_{i=1}^r m_i a_{r-i}},\qquad
H_A(t)=\frac{1}{1-\sum_i m_i t^i}.
\]

Every degree-`+1` derivation is uniquely determined by maps

\[
d|_{V_n}:V_n\longrightarrow A_{n+1};
\]

hence the candidate affine space has dimension

\[
\boxed{M(\mathbf m)=\sum_n m_n a_{n+1}}.
\]

Minimality means that the tensor-length-one component of every image
vanishes.  Since `A_{n+1}=V_{n+1} direct-sum (A_+^2)_{n+1}`, the minimal
candidate affine space has dimension

\[
\boxed{M_{\min}(\mathbf m)
=\sum_n m_n\bigl(a_{n+1}-m_{n+1}\bigr)}.
\]

Since `d^2` is an even derivation, square-zero is equivalent to its
vanishing on `V`.  Expanding in the free-word bases gives a finite system
of homogeneous quadratic equations with the natural coefficient-slot count

\[
\boxed{E(\mathbf m)=\sum_n m_n a_{n+2}};
\]

the slots need not be algebraically independent.

Every degree-preserving graded algebra automorphism has the unique triangular
form

\[
\phi(v)=P_nv+h_n(v),\qquad
P_n\in GL(V_n),\quad
h_n\in\operatorname{Hom}(V_n,(A_+^2)_n).
\]

The converse follows by inducting on generator degree: every decomposable
word of degree `n` uses only generators of degrees strictly below `n`.
Thus, over `\mathbb F_q`,

\[
\boxed{
|G_{\mathbf m}(\mathbb F_q)|
=\prod_n\left(
|GL_{m_n}(\mathbb F_q)|
q^{m_n(a_n-m_n)}\right).
}
\]

If `\mathcal Z_{\mathbf m}(k)` is the quadratic square-zero locus, strict
DG-isomorphism classes are exactly

\[
\boxed{\mathcal Z_{\mathbf m}(k)/G_{\mathbf m}(k)}.
\]

For `(m_1,m_2)=(2,1)`, the formulas give `M=22`, `E=53`, and
`|G(\mathbb F_2)|=96`.  For `(1,2)`, they give `M=13`, `E=27`, and
`|G(\mathbb F_2)|=24`, exactly matching both completed enumerations.

**Status: Proved. Importance 5/5; relevance 5/5.**  A complete proof,
minimal-parameter formula, coproduct decomposition algorithm, independent
explicit-word arithmetic checker, and frozen manifest are in
`CodexAIGC.weighted_general_framework/`.  This is a strict-isomorphism orbit
reduction, not a claim that every weighted quotient has a short classical
normal-form list, and it does not prove general weighted cancellation.

## 14. Boundary correction to Proposition 6.2 and Remark 6.3

Let `A` satisfy the hypotheses of Proposition 6.2 in arXiv:1805.02001v1, so
`H(A)` is a free associative algebra on `n` degree-one classes.  For `n>=1`,
a direct calculation of the complete complex `RHom_A(k,A)` gives

\[
\dim_k H^0=n,\qquad
\dim_k H^m=n^{m-1}(n^2-1)\quad(m\geq1).
\]

Consequently the proposition's Koszul and homological-smoothness conclusions
remain valid, but its non-Gorenstein conclusion is correct only for `n>=2`.
For `n=1`, the total cohomology of `RHom_A(k,A)` is one-dimensional, so `A`
is Gorenstein under the paper's own Definition 6.1.  If `n=0` is admitted,
the separate degenerate case has `A` quasi-isomorphic to `k` and is again
Gorenstein.

The minimal positive-rank counterexample is

\[
A=T_k(x),\qquad |x|=1,\qquad d(x)=0.
\]

An independent bimodule calculation, with the graded opposite convention,
gives

\[
RHom_{A^e}(A,A^e)\simeq A
\]

as right `A^e`-modules.  Thus this rank-one algebra is 0-Calabi--Yau, directly
contradicting the unconditional claim in Remark 6.3.  The calculation uses
the relation `d(v)=(L-R)u`; replacing it by `L+R` in characteristic not two
does not even descend through the augmentation and creates a spurious twist.

**Status: Proved, with independent finite-degree matrix regression checks.
Importance 5/5; relevance 5/5.**  The complete all-degree computation, source locations,
rank-one bimodule/sign audit, and replayable checks are in
`CodexAIGC.prop62_audit/`.  The external arXiv:1711.01156v1 comparison began
as a targeted source verification; it was subsequently completed as a full
20/20-page audit in `CodexAIGC.dg_polynomial_veronese_audit/` and
SESSION-LITERATURE-003.

## 15. Uniform minimal classification for profile `(1,1,r)`

Let

\[
A=T(U\oplus kz),\qquad \dim_kU=2,\qquad |U|=1,\quad |z|=r\geq2.
\]

Every minimal degree-`+1` derivation has the unique signed form

\[
d(u)=q(u),\qquad
d(z)=\tau+a z+(-1)^{r+1}z c,
\]

with `q:U -> U^tensor2`, `a,c in U`, and
`tau in U^tensor(r+1)`.  A literal graded-Leibniz expansion gives

\[
d^2=0
\quad\Longleftrightarrow\quad
\begin{cases}
q\text{ is coassociative},\\
q(a)=a\otimes a,\\
q(c)=c\otimes c,\\
\delta_{r+1}\tau=0.
\end{cases}
\]

Thus `B=U^vee` is a two-dimensional associative nonunital algebra, `a,c`
dualize to an ordered character pair `chi_L,chi_R`, and `tau` is an actual
nonunital bar cocycle of degree `r+1`.  The pure-`U` part of `d^2z` is

\[
d(\tau)-a\tau+(-1)^{r+1}\tau c=-\delta_{r+1}\tau,
\]

which fixes the sign convention in arbitrary characteristic.

Every graded automorphism is uniquely triangular:

\[
u\longmapsto P(u),\qquad z\longmapsto\gamma z+h,
\qquad P\in GL(U),\ \gamma\in k^\times,\ h\in U^{\otimes r}.
\]

For fixed `q,a,c`, the coordinate replacement `z'=gamma z+h` changes

\[
\tau' = \gamma\tau-\delta_r h.
\]

Consequently the minimal strict-isomorphism classes are precisely

\[
\boxed{
\left(B,\chi_L,\chi_R,
[\tau]\in HH^{r+1}_{\mathrm{nu}}
(B,{}_{\chi_L}k_{\chi_R})\right)
/\bigl(\operatorname{Aut}(B)\times k^\times\bigr).
}
\]

When `r>=3`, no generator has the degree immediately above a degree-one
generator, so every differential is automatically minimal and this is the
complete classification for the profile.  When `r=2`, it is the minimal
stratum and the two rank-one normal forms must be added.

For `r>=3`, the candidate-parameter dimension and finite-field graded-group
order are

\[
M_r=2^{r+1}+12,
\qquad |G_r(\mathbb F_q)|=|GL_2(\mathbb F_q)|(q-1)q^{2^r}.
\]

More precisely, the same data classify minimal, uncurved, nonunital graded
`A_infinity` algebras of graded dimension `2t^0+t^(1-r)`.  Write the
negative-degree line as `ke`, with `|e|=1-r`.  Degree and minimality force
all structure maps except `m_2` and
`m_(r+1):B^tensor(r+1) -> ke` to vanish; for `r=2`, minimality is exactly
what excludes the otherwise degree-allowed map `m_1:e -> B`.

In the Keller unsuspended cohomological convention, the arity-`r+2`
Stasheff left side is exactly `-delta(tau)`.  The possible composite of two
higher operations occurs in arity `2r+1` and vanishes termwise because its
inner output is `e`, outside the support of the outer higher operation.
Every degree-preserving `A_infinity` isomorphism is automatically triangular:
only `F_1` and `F_r:B^tensor r -> ke'` can be nonzero.  If
`F_1|_B=phi`, `F_1(e)=gamma e'`, and `F_r=h`, then

\[
\tau'\circ\phi^{\otimes(r+1)}=\gamma\tau-\delta h.
\]

Thus no ad hoc restriction on higher isomorphisms is being imposed after the
grading and minimal/nonunital/uncurved category are fixed.  The result still
does not classify other graded dimensions or nonminimal arbitrary
three-dimensional `A_infinity` algebras.

**Status: Proved; signs independently verified as integral free-word
identities for `2<=r<=8`. Importance 5/5; relevance 5/5.**  The theorem,
parameter checks, restricted higher-algebra boundary, and replayable verifier
are frozen in `CodexAIGC.profile_11r_framework/`.

## 16. Closed class-count formula over every finite field for `(1,1,2)`

Let `q` be any prime power.  In the zero-product algebra block, the
Hochschild differential vanishes and the minimal tensor `tau` lies in
`U^tensor3`.  Its classes are the orbits of the diagonal action

\[
GL_2(\mathbb F_q)\times\mathbb F_q^\times
\curvearrowright U^{\otimes3}.
\]

The number of these orbits, including zero, is

\[
N(q)=
\begin{cases}
q^4+q^3+4q^2+3q+6,&\operatorname{char}\mathbb F_q=2,\\
q^4+q^3+4q^2+4q+6,&\operatorname{char}\mathbb F_q=3,\\
q^4+q^3+4q^2+4q+7,&\operatorname{char}\mathbb F_q\ne2,3.
\end{cases}
\]

This follows from an exact Burnside sum over the four rational conjugacy
types of `GL_2(F_q)`: scalar, Jordan, split semisimple, and irreducible
semisimple.  The small-characteristic corrections come from the tensor cube
of a Jordan block and from order-two/order-three eigenvalue collisions.

Over every finite field there are exactly eight two-dimensional associative
nonunital algebra types: the zero algebra and seven nonzero types.  The seven
nonzero blocks contribute, in a field-independent ordering,

```text
5, 2, 4, 4, 5, 5, 1
```

minimal classes, hence 26 in total.  For five nonseparable/nonunital blocks,
all nonzero invariant factors in the 17 relevant integral bar-complex Smith
forms are 1, so no characteristic rank drop occurs.  The split etale and
quadratic-field blocks have vanishing positive Hochschild cohomology by
separability.  Finally, the nonminimal linear-indecomposable-differential
stratum contributes two classes over every field.  Therefore

\[
\#\operatorname{Iso}_{(1,1,2)}(\mathbb F_q)=N(q)+28,
\]

or explicitly

\[
\boxed{
\begin{cases}
q^4+q^3+4q^2+3q+34,&\operatorname{char}\mathbb F_q=2,\\
q^4+q^3+4q^2+4q+34,&\operatorname{char}\mathbb F_q=3,\\
q^4+q^3+4q^2+4q+35,&\operatorname{char}\mathbb F_q\ne2,3.
\end{cases}}
\]

For example, the total class counts for `q=4,8,9,11,13` are respectively
430, 4,922, 7,684, 16,535, and 31,521.  Genuine extension-field arithmetic
over `F_4/F_8/F_9` independently reproduces all seven nonzero-block
contributions; direct `8 x 8` tensor-cube row reduction checks every group
element for `q=2,3,5,7,11,13` in the zero block.

**Status: Proved with independent exact finite-field and Smith-form
certificates. Importance 5/5; relevance 5/5.**  The conjugacy-type proof,
complete certificate, and three replay routes are frozen in
`CodexAIGC.zero_block_burnside/`.

## 17. Exact `F_2` classification for profile `(1,1,3)`

Here `|x|=|y|=1`, `|z|=3`.  Every differential is minimal and has 28 Boolean
parameters:

\[
d(u)=q(u),\qquad d(z)=\tau+Lz+zR,\qquad \tau\in U^{\otimes4}.
\]

The natural `d^2` target bases contain 62 coefficient slots, of which 56 are
nonzero formal equations.  The structural quotient is

\[
\left(B,\chi_L,\chi_R,
[\tau]\in HH^4_{\mathrm{nu}}
(B,{}_{\chi_L}\mathbb F_2{}_{\chi_R})\right)/GL_2(\mathbb F_2),
\]

and the complete triangular automorphism group has order
`6*2^8=1,536`.  Exact enumeration gives

| quantity | value |
|---|---:|
| based coassociative maps / algebra blocks | 28 / 8 |
| ordered character blocks | 106 |
| raw square-zero differentials | 70,432 |
| objects after cubic translations | 65,656 |
| strict DG-isomorphism classes | **11,098** |
| Burnside fixed-point sum | 17,046,528 |

The zero-product block alone contributes 11,072 classes because
`HH^4=U^tensor4` has dimension 16.  All proper-profile coproduct witnesses
give exactly 16 decomposable classes and 11,082 indecomposable classes, with
no ambiguous recursive atomic multiset.  Seventeen fixed-common-factor
stabilization maps are injective; this is a finite-window cancellation result,
not a general theorem.

**Status: Computationally verified by two independent exact
implementations. Importance 5/5; relevance 5/5.**  The independent verifier
uses literal sparse noncommutative words, checks all 70,432 valid states, all
1,536 Burnside elements, 2,359,296 ordered group-law pairs, and 4,366,784 ANF
slot evaluations.  Frozen reports and certificates are in
`CodexAIGC.f2_113_classification/`.

## 18. Lean propagation from the 53 generator slots to the full free algebra

The previous 53-slot certificate identifies generator-square-zero with the
vanishing of all displayed coefficient formulas.  A new Lean theorem now
propagates that finite condition to every element of the concrete free
algebra over `F_2`.

For arbitrary noncommutative words `u,v`, the recursive sparse differentiator
proves the coefficientwise identity

\[
d^2(uv)=d^2(u)v+u\,d^2(v).
\]

In the direct expansion, the two copies of the cross term `d(u)d(v)` cancel
as Boolean XOR.  Induction on word length therefore shows that square-zero
on the three generators implies square-zero on every word.  A second
induction over the finite sparse-polynomial representation and linearity of
the differentiator gives

\[
\operatorname{SquareZeroOnGenerators}(p)
\Longrightarrow
d^2(q)=0
\quad\text{for every finite sparse polynomial }q.
\]

Combining this with the earlier equivalence yields direct theorems from
`All53SlotsZero` and from the 53 closed formulas to square-zero on the whole
concrete tensor algebra, rather than only on its generating subspace.

**Status: Lean-verified with Lean 4.31.0, no Mathlib, `sorry`, `admit`, or
axioms. Importance 5/5; relevance 5/5.**  The theorem covers arbitrary word
length and arbitrary finite support over `F_2`.  It does not yet package the
construction over an arbitrary base ring, formal power series, quotient
algebras, or the ambient DG category.  The source and replay instructions are
in `CodexAIGC.lean/CodexAIGC.GeneratorSquareZeroExtension.lean` and the Lean
package README.

## 19. Closed class-count formula over every finite field for (1,1,3)

Let \(q\) be any prime power and let \(N_0^{(4)}(q)\) denote the number of
orbits, including zero, for

\[
\operatorname{GL}_2(\mathbb F_q)\times\mathbb F_q^\times
\curvearrowright (\mathbb F_q^2)^{\otimes4}.
\]

An exact Burnside calculation gives the following four-branch PORC formula:

\[
\boxed{
\begin{array}{ll}
q\equiv2\pmod6:&
q^{12}+q^{11}+2q^{10}+2q^9+3q^8+3q^7+5q^6+6q^5+
6q^4+7q^3+6q^2+5q+6,\\[1mm]
q\equiv4\pmod6:&
q^{12}+q^{11}+2q^{10}+2q^9+3q^8+3q^7+5q^6+6q^5+
6q^4+9q^3+8q^2+7q+8,\\[1mm]
q\equiv1\pmod6:&
q^{12}+q^{11}+2q^{10}+2q^9+3q^8+3q^7+6q^6+7q^5+
9q^4+12q^3+11q^2+9q+11,\\[1mm]
q\equiv3,5\pmod6:&
q^{12}+q^{11}+2q^{10}+2q^9+3q^8+3q^7+6q^6+7q^5+
9q^4+10q^3+9q^2+7q+9.
\end{array}}
\]

A finite-field order cannot be \(0\pmod6\), so these branches are exhaustive.
For the seven nonzero two-dimensional associative algebra blocks, the
\(HH^4_{\rm nu}\) orbit contributions are field-independent:

\[
5,\ 2,\ 4,\ 4,\ 5,\ 5,\ 1,
\qquad\text{with total }26.
\]

There is no nonminimal stratum in weight profile \((1,1,3)\).  Consequently

\[
\boxed{
\#\operatorname{Iso}_{(1,1,3)}(\mathbb F_q)
=N_0^{(4)}(q)+26.
}
\]

For \(q=2,3,4,5,7,8,9\), the resulting class counts are respectively

\[
11\,098,\quad 899\,507,\quad 23\,867\,646,\quad 317\,935\,295,
\quad 16\,484\,886\,595,\quad 79\,783\,489\,480,\quad
321\,706\,164\,095.
\]

The zero-block proof again splits \(\operatorname{GL}_2\) into scalar,
Jordan, split semisimple, and irreducible semisimple rational conjugacy
types.  The nonzero Smith factors of
\(J_2(1)^{\otimes4}-I\) are \(1^8,2^2\), so its fixed-space dimension is
eight in characteristic two and six otherwise.  The semisimple tensor
weights have multiplicities \(1,4,6,4,1\); the apparent order-four
corrections in the split and irreducible sums cancel, leaving exactly the
four residue classes above.

For the nonzero blocks, all nonzero Smith factors in the 17 relevant
integer \(\delta_3,\delta_4\) matrices are one.  Only the pairs
\(B_1:(0,0)\), \(B_2:(0,0)\), and
\(B_5:(\epsilon,\epsilon)\) have one-dimensional \(HH^4\); the two etale
blocks have vanishing positive Hochschild cohomology.  This proves the
constant contribution 26 in every characteristic.

**Status: Proved and reproduced by two independent exact implementations.
Importance 5/5; relevance 5/5.**  One verifier constructs every
\(16\times16\) fixed-point matrix for \(q=2,3,4,5,7,8,9\), using genuine
extension-field arithmetic for \(\mathbb F_4,\mathbb F_8,\mathbb F_9\).
The other independently rebuilds the fields, automorphism groups,
characters, ordered-pair orbits, bar ranks, and Smith data.  The theorem,
tables, and replayable certificates are frozen in
[CodexAIGC.all_finite_field_113/](CodexAIGC.all_finite_field_113/).

## 20. An affine-four-space geometric quotient on the infinite-field zero block

Consider the zero-product minimal block of profile `(1,1,2)`:

\[
d(x)=d(y)=0,\qquad d(z)=\tau\in V^{\otimes3},
\qquad V=kx\oplus ky.
\]

Quadratic translations of \(z\) do not change \(\tau\), so strict DG
isomorphism is the diagonal action

\[
(g,s)\cdot\tau=s\,g^{\otimes3}\tau,
\qquad (g,s)\in\operatorname{GL}(V)\times k^\times.
\]

The two independent wedge contractions of \(\tau\) form a matrix
\(W_\tau:M\to V\otimes\det V\).  The original action factors through the
split surjection

\[
(g,s)\longmapsto h=s\det(g)g
\]

onto an effective copy of \(\operatorname{GL}_2\), with
\(W_{\rho(h)\tau}=hW_\tau\) for
\(\rho(h)\tau=(\det h)^{-1}h^{\otimes3}\tau\).  On the invariant dense open
set

\[
\Omega=\{\tau:\det W_\tau\ne0\},
\]

define

\[
\boxed{
N_\tau=\det(W_\tau)(W_\tau^{-1})^{\otimes3}\tau.
}
\]

Then \(W_{N_\tau}=I_2\), and \(N_\tau\) is a complete invariant over every
field.  More strongly, if

\[
\mathcal S=W^{-1}(I_2)
=\{(A,P,P-1,Q+1,P,Q,Q,D):A,P,Q,D\in k\},
\]

where the eight tensor coordinates are ordered
`000,001,010,011,100,101,110,111`, then

\[
\Omega\longrightarrow\mathcal S\times\operatorname{GL}_2,
\qquad \tau\longmapsto(N_\tau,W_\tau)
\]

is a regular isomorphism with inverse \((N,W)\mapsto\rho(W)N\).  The
effective group acts by left translation on the second factor.  Consequently

\[
\boxed{
\Omega/(\operatorname{GL}(V)\times\mathbb G_m)
\simeq\mathcal S\simeq\mathbb A_k^4
}
\]

as a geometric quotient, not merely as a bijection of \(k\)-point orbits.
No division by two or three occurs, so the statement includes
characteristics two and three.  Complete finite checks recover 16 rank-two
orbits over \(\mathbb F_2\) and 81 over \(\mathbb F_3\), exactly the
\(2^4\) and \(3^4\) slice points.

When \(\operatorname{char}k\ne3\), the tensor representation additionally
splits as

\[
V^{\otimes3}\simeq
\operatorname{Sym}^3V\oplus(V\otimes\det V)^{\oplus2}.
\]

On \(\Omega\), the symmetric-cubic invariant

\[
F_\tau=\det(W_\tau)\operatorname{Sym}^3(W_\tau^{-1})f_\tau
\]

is the same four-dimensional quotient written in binary-cubic coordinates.
For the rank-one boundary, the row direction gives a parameter in
\(\mathbb P^1\).  On each row chart and on the further open set \(EK\ne0\),
the stabilizer has a unique regular normal form

\[
(A,B,C,E)=(1,I,0,J),\qquad J\ne0.
\]

Thus a local quotient is
\(\mathbb A^1_t\times\mathbb A^1_I\times\mathbb G_{m,J}\).  On the overlap,
with \(s=t^{-1}\) and lift \(h=\operatorname{diag}(t^{-1},1)\), the transition
functions are

\[
I_1=t^{-1}I_0,\qquad K_1=t^{-2}K_0,
\qquad J_1=t^{-3}J_0.
\]

**Status: Proved, exact-check replayed, and independently audited twice.
Importance 5/5; relevance 5/5.**  This section records the original dense
open result.  Sections 22--26 below complete its rank-one boundary, describe
the rank-zero binary-cubic boundary with precise small-characteristic limits,
classify all nonzero blocks as strict \(k\)-rational orbits, and determine
coproduct decomposability for the full profile.  The dense-open theorem and
certificate are in
[CodexAIGC.infinite_zero_block/](CodexAIGC.infinite_zero_block/).

## 21. Correcting the homology of the nontrivial DG polynomial normal form

The nontrivial normal form in arXiv:1711.01156v1 is

\[
A=k[x_1,\ldots,x_n],\qquad |x_i|=1,
\qquad d(x_i)=x_1x_i.
\]

For every degree-\(q\) monomial \(f\), the graded Leibniz rule gives

\[
d(f)=\left(\sum_{j=1}^{q}(-1)^{j-1}\right)x_1f
=\begin{cases}
x_1f,&q\text{ odd},\\
0,&q\text{ even}.
\end{cases}
\]

This identity remains valid in characteristic two.  Since multiplication by
\(x_1\) is injective, it follows that

\[
H^{2q+1}(A)=0,
\qquad
H^{2q}(A)\cong k[x_2,\ldots,x_n]_{2q}.
\]

The multiplication is the ordinary multiplication of the even-degree
pieces.  Therefore the correct cohomology algebra is

\[
\boxed{
H(A)\cong k[x_2,\ldots,x_n]^{(2)},
}
\]

the second Veronese subalgebra, rather than the polynomial algebra freely
generated by all quadratic monomials.  For \(n=3\), the smallest explicit
counterexample is

\[
H(A)\cong k[a,b,c]/(ac-b^2),
\quad a=[x_2^2],\ b=[x_2x_3],\ c=[x_3^2].
\]

This distinction propagates through the homological claims as follows.

- The inclusion \(k[x_2,\ldots,x_n]^{(2)}\hookrightarrow A\) consists of
  cocycles and induces the displayed cohomology isomorphism.  Hence the
  formality part of Theorem 5.2 remains valid.
- Put \(m=n-1\).  For \(m\ge2\), the Veronese cone has Krull dimension \(m\)
  but embedding dimension \(\binom{m+1}{2}>m\) at its vertex.  It is singular,
  so the formal DG algebra is not homologically smooth.  Thus every
  nontrivial case with \(n\ge3\) fails the claimed smoothness and cannot be
  Calabi--Yau.
- The canonical module of the second Veronese is
  \(\bigoplus_q k[x_2,\ldots,x_n]_{2q-m}\).  Including the low-dimensional
  exceptions, the nontrivial normal form is Gorenstein exactly for
  \(n=1\), \(n=2\), or odd \(n\).  In particular, every even \(n\ge4\) is a
  counterexample to the universal Gorenstein assertion.

The differential/isomorphism classification in Theorems 3.1 and 4.1 and
Corollaries 4.2 and 4.3 does not use the erroneous freeness step and survives
the audit.  Theorem 6.2 remains a conditional statement for objects whose
cohomology really is a degree-two polynomial algebra, but Proposition 5.1
does not supply that hypothesis when \(n\ge3\); consequently Corollary 6.3
is false in that range.  Theorem 6.4 follows the separate degree-one
polynomial route.  Its rank-one Corollary 6.5 agrees with the independent
\(A^e\)-resolution showing \(k\langle x\rangle=k[x]\) with zero differential
is \(0\)-Calabi--Yau, and directly conflicts with the rank-one assertion in
arXiv:1805.02001v1 Proposition 6.2/Remark 6.3.

**Status: Proved, independently matrix-checked, and audited against all
20/20 physical pages of arXiv:1711.01156v1. Importance 5/5; relevance
5/5.**  Exact computations over \(\mathbb F_2,\mathbb F_3,\mathbb F_5\) for
\(1\le n\le6\) and degrees through ten give 198 matching cohomology-dimension
checks.  The finite certificate and mathematical correction are in
[CodexAIGC.dg_polynomial_veronese_audit/](CodexAIGC.dg_polynomial_veronese_audit/);
the page-by-page source record, dependency graph, and relation to the target
paper are in [CodexAIGC.literature_work/](CodexAIGC.literature_work/).

## 22. Complete rank-one zero-block boundary when the characteristic is not three

Continue with the zero-product minimal block

\[
d(x)=d(y)=0,\qquad d(z)=\tau\in V^{\otimes3}.
\]

Fix a rank-one row direction and normalize the contraction matrix to
\(W=e_0(1,t)\).  The effective stabilizer is

\[
P=\left\{
\begin{pmatrix}1&a\\0&b\end{pmatrix}:a\in k,\ b\in k^\times
\right\}.
\]

When \(\operatorname{char}k\ne3\), write the remaining symmetric-cubic
coordinates as \((A,B,C,E)\).  Their action is

\[
\begin{aligned}
A'&=b^{-1}(A+3aB+3a^2C+a^3E),\\
B'&=B+2aC+a^2E,\qquad
C'=b(C+aE),\qquad E'=b^2E.
\end{aligned}
\]

On \(E\ne0\), define

\[
I=B-\frac{C^2}{E},\qquad
K=A-\frac{3BC}{E}+\frac{2C^3}{E^2},\qquad
J=K^2E.
\]

The \(K\ne0\) locus has the unique normal form
\((1,I,0,J)\), \(J\ne0\).  The previously missing \(K=0\) locus has normal
forms

\[
(0,I,0,\varepsilon),\qquad
(I,[\varepsilon])\in
k\times k^\times/(k^\times)^2,
\]

and effective stabilizer \(\mu_2\).  Its coarse quotient retains only \(I\).
Scheme-theoretically the \(J=0\) fiber is defined by \(K^2=0\); its reduced
point set is one geometric orbit, but the fiber is a nonreduced thickening.

For \(E=0\) and \(\operatorname{char}k\ne2,3\), the remaining normal forms are

\[
(H,0,1,0),\quad H=AC-\frac34B^2;\qquad
(0,B,0,0),\ B\ne0;\qquad
(1,0,0,0);\qquad 0.
\]

In characteristic two, the \(C\ne0\) layer instead has the complete
\(k\)-rational parameters

\[
\boxed{
(B,[D])\in k\times k/\{u^2+Bu:u\in k\},\qquad D=AC.
}
\]

Its stabilizer is \(\ker(u\mapsto u^2+Bu)\): it is the constant
\(\mathbb Z/2\) group when \(B\ne0\) and \(\alpha_2\) when \(B=0\).
The \(C=0\) normal forms are the same as above.  On the two row charts,

\[
I_1=t^{-1}I_0,\quad K_1=t^{-2}K_0,\quad
J_1=t^{-3}J_0,\quad H_1=t^{-2}H_0.
\]

One subtle closure correction is essential.  On \(E\ne0\), \(K=0\) is

\[
AE^2-3BCE+2C^3=0.
\]

In characteristic two this polynomial is \(E(AE+BC)\), so saturation by
\(E\) gives the true closure \(AE+BC=0\), rather than the spurious entire
\(E=0\) component.

**Status: Proved and independently audited. Importance 5/5; relevance
5/5.**  Complete \(\mathbb F_2\) and \(\mathbb F_5\) orbit fibers, independent
Gröbner saturation, transition identities, stabilizers, and finite-field
regressions pass in
[CodexAIGC.infinite_zero_rank1_boundary/](CodexAIGC.infinite_zero_rank1_boundary/).

## 23. Complete rank-one zero block in characteristic three

The binary-cubic direct-sum splitting used above fails in characteristic
three, but an eight-coordinate affine section avoids division by three.
For a row \(r=(1,t)\), put \(d=1+t\) and write

\[
\tau=(A,B,B-1,C,B-t,C,C,E).
\]

The same parabolic \(P\) acts by

\[
A'=b^{-1}(A-da+a^3E),\qquad
B'=B-aC+a^2E,\qquad
C'=b(C+aE),\qquad E'=b^2E.
\]

Define

\[
I=B-\frac{C^2}{E},\qquad
K=A+d\frac CE-\frac{C^3}{E^2},\qquad
J=K^2E,\qquad H=AC-dB.
\]

For every characteristic-three field the complete mutually exclusive list is:

\[
\begin{array}{c|c}
\text{locus}&\text{normal form and parameters}\\ \hline
E\ne0,\ K\ne0&(1,I,0,J),\quad I\in k,\ J\in k^\times\\
E\ne0,\ K=0&(0,I,0,E),\quad I\in k,\ [E]\in k^\times/(k^\times)^2\\
E=0,\ C\ne0&(H,0,1,0),\quad H\in k\\
E=C=0,\ d\ne0&(0,B,0,0),\quad B\in k.
\end{array}
\]

There is one exceptional row direction \(d=0\), namely
\([r_0:r_1]=[1:-1]\).  On its \(E=C=0\) boundary each \(B\) gives two
orbits, represented by \((0,B,0,0)\) and \((1,B,0,0)\), with stabilizers
\(P\) and \(\mathbb G_a\), respectively.  The chart transition is

\[
I_1=t^{-1}I_0,\quad K_1=t^{-2}K_0,\quad
J_1=t^{-3}J_0,\quad H_1=t^{-2}H_0,\quad d_1=t^{-1}d_0.
\]

For \(q=3^m\), an ordinary row has \(q^2+3q\) orbits and the exceptional row
has \(q^2+4q\).  Hence

\[
\boxed{\#\{\operatorname{rank}W=1\text{ orbits over }\mathbb F_q\}
=q(q+2)^2.}
\]

**Status: Proved and independently audited. Importance 5/5; relevance
5/5.**  Complete \(\mathbb F_3^8\) enumeration gives rank distribution
\(6,75,81\); an independent \(\mathbb F_9\) enumeration gives \(1089\)
rank-one orbits.  The theorem and replay certificate are in
[CodexAIGC.char3_rank1_boundary/](CodexAIGC.char3_rank1_boundary/).

## 24. Rank-zero tensors, binary cubics, and cubic algebras

For the zero-product block, \(W_\tau=0\) exactly when

\[
\tau=Ae_{000}
+B(e_{001}+e_{010}+e_{100})
+C(e_{011}+e_{101}+e_{110})
+De_{111}.
\]

Thus the rank-zero space is the divided symmetric tensor representation
\(\Gamma^3(V)=(V^{\otimes3})^{S_3}\).  The natural map

\[
\Gamma^3(V)\longrightarrow\operatorname{Sym}^3(V),\qquad
(A,B,C,D)\longmapsto AX^3+3BX^2Y+3CXY^2+DY^3
\]

is an equivariant isomorphism exactly when \(\operatorname{char}k\ne3\).
The translation-rigidified linear group
\(G_0=\operatorname{GL}_2\times\mathbb G_m\) maps by the split epimorphism

\[
\Phi_0(g,s)=s\det(g)g
\]

onto the twisted action
\(\rho(h)f=(\det h)^{-1}\operatorname{Sym}^3(h)f\); its kernel is
\(\{(tI,t^{-3})\}\).

Delone--Faddeev therefore gives, for every field of characteristic not
three,

\[
\boxed{
\{\operatorname{rank}W=0\text{ strict orbits}\}
\longleftrightarrow
\{\text{three-dimensional commutative unital }k\text{-algebras}\}/\simeq .
}
\]

At the level of \(k\)-points, the effective stabilizer is the automorphism
group of the cubic algebra, and the \(G_0\)-stabilizer additionally contains
the central kernel above.  This rigidified stabilizer does not include the
quadratic-translation subgroup
\(T_2\simeq\mathbb G_a^4\) restored in Sections 33 and 38.  In characteristic
two this sentence makes no smoothness claim about the stabilizer group scheme.
Over an algebraically closed field of characteristic different from two and
three, the four orbits are represented by

\[
0,\qquad X^3,\qquad X^2Y,\qquad XY(X-Y),
\]

with the strict closure chain

\[
\{0\}\subset\overline{\mathcal O_{X^3}}
\subset\overline{\mathcal O_{X^2Y}}
\subset\overline{\mathcal O_{XY(X-Y)}}.
\]

Over an arbitrary field of characteristic different from two and three, the
squarefree layer is classified by étale cubic algebras:
\(k^3\), \(k\times K_2\), or a separable cubic field \(K_3\), with the
extension itself retained.  Discriminant square class records only the sign
character of the Galois action and is not a complete invariant.  In
characteristic two the same cubic-algebra correspondence remains exact.
The reduction recorded in this section is completed in Section 27: over
arbitrary fields of characteristic two, including imperfect ones, the strict
orbit table consists of four fixed algebras, \(k\times L\) for each quadratic
field extension, and each cubic field extension.

In characteristic three the map to ordinary binary cubics loses the two
mixed coordinates.  Over a perfect field, every orbit has exactly one of

\[
0,\quad (0,1,0,0),\quad (1,0,0,0),\quad
(1,1,0,0),\quad (1,0,c,0),
\]

where the last parameter is
\(c\in k^\times/(k^\times)^2\).  Hence the number of orbits is

\[
\boxed{4+\lvert k^\times/(k^\times)^2\rvert.}
\]

It is five over an algebraically closed field and six over every finite
field of characteristic three.  Complete \(\mathbb F_3\) and
\(\mathbb F_9\) enumerations verify the listed orbit sizes.  Section 28
completes the imperfect-field reduction by an explicit table indexed by
square classes and embedded degree-three intermediate fields of
\(k/k^3\).

**Status: Proved within the displayed characteristic boundaries and
independently audited after correcting the characteristic-three scope.
Importance 5/5; relevance 5/5.**  The theorem, finite certificates, version-pinned primary-source
audit, and literature catalog are in
[CodexAIGC.binary_cubic_boundary/](CodexAIGC.binary_cubic_boundary/).

## 25. All nonzero minimal blocks over an arbitrary field

Let \(\operatorname{QExt}_2(k)\) denote the set of \(k\)-isomorphism classes
of quadratic field extensions, including purely inseparable extensions in
characteristic two.  The six fixed nonzero two-dimensional associative
nonunital algebra blocks contribute

\[
5,\quad2,\quad4,\quad4,\quad5,\quad5
\]

strict \(k\)-rational DG classes.  Every quadratic field extension \(L/k\)
gives one additional unital block \(B_7(L)=L\), with one class.  Consequently

\[
\boxed{
\#\{\text{nonzero minimal strict classes}\}
=25+\#\operatorname{QExt}_2(k).
}
\]

The only one-dimensional nonzero Hochschild families occur in three fixed
blocks, with scalar weights \(u^{-3}\), \(b^{-4}\), and \(u^{-3}\).
For a unital algebra with zero left and right characters, insertion of the
unit contracts the nonunital bar complex; this proves the vanishing needed
for inseparable quadratic fields without invoking separability.

This statement concerns strict \(k\)-rational orbit sets and
\(H_B(k)\)-stabilizer groups.  It does not claim a complete quotient-stack
description in characteristic two.  For example, the automorphism schemes
of \(k[\epsilon]/(\epsilon^2)\) and of a purely inseparable quadratic field
have nonreduced infinitesimal directions even though their \(k\)-point
groups give the orbit counts above.

The same block table determines coproduct decomposability.  Every baseline
class contributes \(6+\#\operatorname{QExt}_2(k)\); block \(B_1\)
contributes four further classes and \(k\times k\) contributes three further
same-ideal-support classes.  Thus

\[
\boxed{
\#\{\text{decomposable nonzero minimal classes}\}
=13+\#\operatorname{QExt}_2(k),\qquad
\#\{\text{indecomposable ones}\}=12.
}
\]

**Status: Proved, exact-check replayed, and independently re-audited after
the characteristic-two stack boundary was corrected. Importance 5/5;
relevance 5/5.**  The frozen theorem and certificate are in
[CodexAIGC.infinite_nonzero_blocks/](CodexAIGC.infinite_nonzero_blocks/).

## 26. Coproduct decomposability of the full profile \((1,1,2)\)

Let \(\mathcal Z(k)\) be the strict orbit set of tensors
\(\tau\in V^{\otimes3}\) in the zero-product minimal block.  A zero-block
object is a nontrivial coproduct if and only if

\[
\boxed{\tau=0\quad\text{or}\quad
\tau=c\,v^{\otimes3}\ \text{for some }c\in k^\times,\ 0\ne v\in V.}
\]

These are exactly two strict orbits over every field.  For necessity, the
only profile splittings are \((1)+(1,2)\) and \((1,1)+(2)\).  In the first
case, write the differential in the \((1,2)\) factor as

\[
d(w)=a v^3+bvw+cwv.
\]

After a triangular image \(w\mapsto\gamma z+h(x,y)\), the two terms involving
\(z\) are \(b\gamma\,\ell z\) and \(c\gamma\,z\ell\).  They are independent
free words, whereas \(d(\gamma z+h)=\gamma\tau\) contains no \(z\), so
\(b=c=0\) and \(\tau\) is a pure cube.  The second splitting forces
\(\tau=0\).  Conversely, a complement to the line \(kv\) displays the
required free-product factorization.

Both nonminimal normal forms are decomposable:

\[
(dv,dw,dz)=(z,0,0),\qquad(z,w^2,0)
\]

split as the contractible \((v,z)\) factor free-product the \(w\) factor.
Combining this observation with Section 25 gives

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

These equations are cardinal/set-stratum formulas; they make sense without
assuming finiteness.  For every finite field there is one quadratic extension,
so exactly \(18\) classes are decomposable.  The indecomposable count is
\(N(q)+10\), recovering \(62\) over \(\mathbb F_2\).

**Status: Proved over every field and independently checked against the full
\(\mathbb F_2\) factorization census. Importance 5/5; relevance 5/5.**
This theorem does not assert cancellation or unique factorization in the
full weighted coproduct monoid.  The pure-cube theorem and finite replay are
in [CodexAIGC.zero_block_coproduct_boundary/](CodexAIGC.zero_block_coproduct_boundary/);
the full formula also uses the nonzero-block support theorem in
[CodexAIGC.infinite_nonzero_blocks/](CodexAIGC.infinite_nonzero_blocks/)
and the two arbitrary-field nonminimal forms in
[CodexAIGC.general_field_112/](CodexAIGC.general_field_112/).

## 27. Complete rank-zero table in characteristic different from three

Let \(V\) be two-dimensional, let

\[
X_0=\Gamma^3(V),
\qquad
G=\operatorname{GL}(V)\times\mathbb G_m,
\]

and let strict orbits mean \(X_0(k)/G(k)\).  Write
\(\operatorname{QExt}_2(k)\) and \(\operatorname{FExt}_3(k)\) for the
\(k\)-isomorphism classes of quadratic and cubic field extensions.

For every field \(k\) of characteristic different from three, the twisted
Delone--Faddeev correspondence and the classification of three-dimensional
commutative unital \(k\)-algebras give the following disjoint strict-orbit
table:

1. \(k\oplus\mathfrak m\), with \(\dim_k\mathfrak m=2\) and
   \(\mathfrak m^2=0\);
2. \(k[t]/(t^3)\);
3. \(k\times k[\epsilon]/(\epsilon^2)\);
4. \(k^3\);
5. \(k\times L\), one class for every
   \(L\in\operatorname{QExt}_2(k)\);
6. \(E\), one class for every \(E\in\operatorname{FExt}_3(k)\).

Consequently

\[
\boxed{
\#\bigl(X_0(k)/G(k)\bigr)
=4+\#\operatorname{QExt}_2(k)+\#\operatorname{FExt}_3(k).
}
\]

In characteristic two, the quadratic list includes purely inseparable
extensions, while every cubic field extension is separable.  The proof does
not assume that every cubic algebra is monogenic: the square-zero local
algebra and \(k^3\) over \(\mathbb F_2\) are retained by the two-generator
Delone--Faddeev table.  The arbitrary-characteristic-two proof, explicit
multiplication certificates, and independent finite regression are frozen in
[CodexAIGC.arbitrary_char2_rankzero/](CodexAIGC.arbitrary_char2_rankzero/).

This is a strict \(k\)-point statement.  The inertia at a cubic algebra \(A\)
retains the ineffective \(\mathbb G_m\)-kernel and
\(\operatorname{Aut}_{k\text{-alg}}(A)\); purely inseparable cases may be
non-smooth.  Neither the affine GIT quotient nor the quotient stack is the
displayed orbit set.

**Status: Proved, executable certificate passed, and independent P0--P3
audit green. Importance 5/5; relevance 5/5.**

## 28. Complete rank-zero table over every characteristic-three field

Assume \(\operatorname{char}k=3\), put \(K=k^3\), and let

\[
\mathcal I_3(k/K)
=\{L:K\subset L\subset k,\ [L:K]=3\}.
\]

These are actual embedded intermediate fields.  After choosing
\(t_L\in L\setminus K\) for each \(L\in\mathcal I_3(k/K)\), the twisted
\(\operatorname{GL}_2(k)\)-orbit set of \(\Gamma^3(k^2)\), equivalently the
strict orbit set for the original
\(\operatorname{GL}_2(k)\times k^\times\) action, has the stratified
parameterization

\[
\boxed{
\{0,m,r_0,r_1\}
\sqcup k^\times/(k^\times)^2
\sqcup
\coprod_{L\in\mathcal I_3(k/K)} k^2.
}
\]

Here \(Q=(A,D)\).  The four fixed classes respectively cover the zero tensor,
the nonzero \(Q=0\) tensor, and the two rational-projective-\(Q\)
zero/\(B\)-nonzero fibers.  Square classes parameterize the remaining
rational-\(Q\) fiber.  For every nonrational projective \(Q\), its orbit
invariant is the embedded field \(K(Q)=L\), and the exact \(k\)-point
stabilizer is trivial for the effective twisted action, leaving the full
\((B,C)\in k^2\) fiber.

The last coproduct is indexed by embedded \(L\subset k\), not merely by
abstract \(K\)-isomorphism classes.  If \(k\) is perfect, then \(K=k\) and
the last stratum is empty, recovering
\(4+|k^\times/(k^\times)^2|\).  Triviality of the effective \(k\)-point
stabilizer does not imply a trivial stabilizer group scheme: the latter has
infinitesimal directions, and the original action also retains its
ineffective \(\mathbb G_m\)-kernel.

**Status: Proved and exact-checked after the P3 exposition/escaping repair.
Importance 5/5; relevance 5/5.**  The theorem, certificate, and final manifest
are frozen in
[CodexAIGC.imperfect_char3_rankzero/](CodexAIGC.imperfect_char3_rankzero/).

## 29. Linearizable cancellation and separated-support Krull--Schmidt

For a connected augmented tensor DG algebra \(A\), set

\[
Q(A)=A_+/(A_+)^2.
\]

A strict class is **linearizable** if it admits a presentation
\((T(V),d)\) with \(d(V)\subseteq V\).  Passing to indecomposables associates
to it the finite-dimensional positive graded complex \((V,d)\).  A strict DG
isomorphism induces an isomorphism on these complexes, and every complex
isomorphism extends uniquely to a strict tensor-DG isomorphism.  Moreover,

\[
\boxed{Q(B*_kC)=Q(B)\oplus Q(C).}
\]

Thus the linearizable strict isoclasses form a coproduct submonoid naturally
isomorphic to the direct-sum monoid of finite-dimensional positive graded
complexes.  Every such complex has the unique decomposition

\[
C\cong
\bigoplus_{n>0}S_n^{\oplus\dim H^n(C)}
\oplus
\bigoplus_{n>0}D_n^{\oplus\operatorname{rank}d_n},
\]

where \(S_n\) is a one-dimensional sphere block and \(D_n\) is the adjacent
two-term contractible disk block.  Hence the linearizable isoclass submonoid
is free commutative and cancellative over every field.  This is an isoclass
monoid theorem, not an equivalence of full morphism categories: nonlinear
triangular automorphisms of a pure-linear presentation can still exist.

There is also an ambient theorem.  For a finite support
\(S\subset\mathbb Z_{>0}\), put

\[
\Sigma_{\ge2}(S)
=\{s_1+\cdots+s_r:r\ge2,\ s_i\in S\}.
\]

If

\[
\boxed{
(S\cup(S+1))\cap\Sigma_{\ge2}(S)=\varnothing,
}
\]

then every differential and every graded algebra morphism between objects
supported in \(S\) is automatically linear.  Profile additivity also forces
every ambient coproduct factor to remain supported in \(S\).  Therefore these
objects have ambient Krull--Schmidt uniqueness and cancellation in the full
weighted tensor-DG category.  In particular this applies, for every
\(m\ge2\), to all supports contained in \([m,2m-2]\).  The first excluded
weight \(2m-1\) admits \(d(x)=0,d(z)=x^2\); this only proves sharpness of
automatic linearity and is not a cancellation counterexample.

**Status: Proved over every field; both independent verifiers and the final
P0--P3 audit passed. Importance 5/5; relevance 4/5.**  The paper proof and
the independent \(499/207/61\), \(318/443/0\) finite regression are frozen in
[CodexAIGC.weighted_linearizable_cancellation/](CodexAIGC.weighted_linearizable_cancellation/).

## 30. Complete strict \((1,1,2)\) parameter classification over every field

Let \(\mathcal Z_r(k)\) denote the strict zero-product minimal stratum with
\(\operatorname{rank}W=r\), and let \(\mathcal N(k)\) denote the nonzero
minimal stratum.  The preceding results assemble into the disjoint
classification

\[
\boxed{
\operatorname{Iso}_{(1,1,2)}(k)
\simeq
\{\mathrm{NM}_0,\mathrm{NM}_1\}
\sqcup\mathcal N(k)
\sqcup\mathcal Z_2(k)
\sqcup\mathcal Z_1(k)
\sqcup\mathcal Z_0(k).
}
\]

Every term is now explicitly parameterized:

- \(\mathrm{NM}_0,\mathrm{NM}_1\) are the two arbitrary-field rank-one
  nonminimal normal forms of Section 5 and R013;
- \(\mathcal N(k)\) is the six fixed nonzero algebra blocks together with one
  block per quadratic field extension, with
  \(25+\#\operatorname{QExt}_2(k)\) strict classes (Section 25/R038);
- \(\mathcal Z_2(k)\simeq k^4\) is the normalized \(W=I\) affine-four-space
  quotient (Section 20/R033);
- \(\mathcal Z_1(k)\) is the complete two-chart characteristic-not-three
  table of Section 22/R035 or the eight-coordinate characteristic-three
  slice of Section 23/R036;
- \(\mathcal Z_0(k)\) is the six-family table of Section 27/R040 when
  \(\operatorname{char}k\ne3\), and the embedded-intermediate-field table of
  Section 28/R041 when \(\operatorname{char}k=3\).

The rank of \(W\), the zero/nonzero algebra product, and the linear part of
the differential are invariant disjoint strata, so the component
classifications neither overlap nor omit a strict class.  This proves a
complete strict \(k\)-rational parameter classification over an arbitrary
field by combining R013/R033/R035/R036/R038/R040/R041.

The word **strict** is essential.  These parameter sets classify
\(G(k)\)-orbits.  They do not identify a quotient scheme, and they do not
classify the generally nonreduced stabilizer group schemes retained by the
quotient stack.

**Status: Proved by exhaustive stratum assembly from independently audited
components. Importance 5/5; relevance 5/5.**

## 31. Abstract arbitrary-letter \(\mathbf F_2\) derivation extension in Lean

Let Letter be an arbitrary Lean type, let Word Letter be the free
noncommutative word monoid, and let Poly Letter be the finite sparse list
representation with Boolean coefficients. Equality and zero are interpreted
coefficientwise, so repeated occurrences of the same word cancel by XOR.
For an arbitrary generator assignment with finite sparse values

\[
\delta:\operatorname{Letter}\longrightarrow
\operatorname{Poly}(\operatorname{Letter}),
\]

CodexAIGC.AbstractF2FreeDerivation.lean constructs the recursive word
operation \(d_{\mathrm w}\) and its \(\mathbf F_2\)-linear polynomial extension
\(d_{\mathrm p}\). It proves the following statements.

1. \(d_{\mathrm w}\) is the unique word operation with the prescribed
   generator values, zero on the empty word, and the Leibniz rule.
2. \(d_{\mathrm p}\) is the unique linear extension and satisfies polynomial
   Leibniz coefficientwise.
3. For all words \(u,v\),

   \[
   d_{\mathrm w}^{\,2}(uv)
   =d_{\mathrm w}^{\,2}(u)v+u\,d_{\mathrm w}^{\,2}(v).
   \]

   The two middle copies of \(d(u)d(v)\) cancel in characteristic two.
4. Square-zero on every one-letter word implies square-zero on every word and
   every finite sparse polynomial.

The separate file
CodexAIGC.AbstractF2FreeDerivationSpecialization.lean proves literal
computational agreement with the frozen three-letter implementation.
Consequently the old 53-slot hypothesis enters the arbitrary-letter theorem
and returns the concrete all-polynomial square-zero conclusion; this is not
merely an informal analogy between two encodings.

The historical boundary of R044 is essential: its coefficient object is
\(\mathbf F_2\).  R050 subsequently supplies the arbitrary-coefficient
Koszul-sign extension in a separate finite sparse model.  Neither package
constructs a quotient presentation of the tensor algebra, formal-series
completion, category of DG morphisms, or formal 80-orbit quotient. Both R044 files compile
under Lean 4.31.0 with no Mathlib dependency and with no sorry, admit, custom
axiom, unsafe definition, or opaque declaration. Standard Lean logical
dependencies such as propext, Quot.sound, and Classical.choice are not being
advertised away.

**Status: Lean-verified and independently audited (R044). Importance 5/5;
relevance 5/5.**

## 32. Stronger weighted coproduct Krull--Schmidt frontiers

Fix a field \(k\), a finite-dimensional positively graded generator space
\(V\), and strict degree-preserving unital DG isomorphisms of \(T(V)\).

### 32.1 Generator-separated supports

For a finite \(S\subset\mathbf Z_{>0}\), put

\[
\Sigma_{\ge2}(S)
=\{s_1+\cdots+s_r:r\ge2,\ s_i\in S\}.
\]

**Theorem 32.1 (R045).** If

\[
\boxed{S\cap\Sigma_{\ge2}(S)=\varnothing,}
\]

then every finite-generator tensor DG algebra supported in \(S\) has ambient
Krull--Schmidt uniqueness and cancellation for the strict coproduct, over
every field.

Here cancellation is asserted in the factor-closed submonoid of
\(S\)-supported objects: if \(A,B,C\) are supported in \(S\) and
\(A*_kC\cong B*_kC\), then \(A\cong B\). The word ambient means that an
\(S\)-supported object is allowed to be decomposed in the whole weighted
category and every such factor is proved to return to the same family. It
does not claim cancellation against an arbitrary common factor supported
outside \(S\).

Indeed, a graded algebra map between two such tensor algebras is linear on
generators because \(T(W)_s=W_s\) for \(s\in S\). The coordinates of the
differential dualize to a finite colored multioperator structure on
\(E=V^\vee\). A graded subspace is a multioperator ideal exactly when it is a
submodule for the associative ring generated by all partial operations and
all weight projections. The projections are necessary: without them an
abstract submodule need not be graded.

For an indecomposable ideal \(I\), Fitting decomposition shows that its
centroid \(\operatorname{End}_R(I)\) is local. Given two decompositions, the
canonical projections \(p_{J_j}|_I\), rather than arbitrary module
isomorphisms, are homomorphisms of every operation. Since

\[
\sum_j p_Ip_{J_j}|_I=1_I,
\]

one summand is invertible in the local centroid; the induced idempotent on
\(J_j\) then proves that \(p_{J_j}|_I\) is an actual multioperator
isomorphism. Induction yields uniqueness. Finally,

\[
Q(B*_kC)=Q(B)\oplus Q(C)
\]

forces every ambient factor of an object supported in \(S\) to remain
supported in \(S\), so fixed-support uniqueness is genuinely ambient and
gives cancellation.

This strictly improves Section 29: every support in the full interval
\([m,2m-1]\), \(m\ge2\), satisfies the new condition. It includes nonlinear,
non-linearizable objects such as

\[
|x|=m,\quad |z|=2m-1,\qquad dx=0,\quad dz=x^2.
\]

### 32.2 The full three-layer family

**Theorem 32.2 (R046).** For every \(m\ge3\), all objects supported in

\[
\boxed{\{m,2m-1,2m\}}
\]

also have ambient Krull--Schmidt uniqueness and cancellation.

The same quantifier convention applies: cancellation compares three objects
in the \(\{m,2m-1,2m\}\)-supported, factor-closed submonoid, while ambient
factorization is tested in the whole weighted category.

Write \(X=V_m\), \(Z=V_{2m-1}\), and \(Y=V_{2m}\). Degree considerations give

\[
dX=dY=0,\qquad dZ=L+q,\qquad
L:Z\to Y,\quad q:Z\to X\otimes X.
\]

The full triangular automorphism has parameters
\(P\in GL(X)\), \(Q\in GL(Z)\), \(R\in GL(Y)\), and
\(H:Y\to X\otimes X\), and acts by

\[
L'=RLQ^{-1},\qquad
q'=(P\otimes P)qQ^{-1}+HLQ^{-1}.
\]

Hence the complete strict invariant is

\[
\boxed{
[(X,\ker L,q|_{\ker L})],\quad
\operatorname{rank}L,\quad
\dim\operatorname{coker}L.}
\]

Choosing \(Z=\ker L\oplus U\) and \(Y=L(U)\oplus C\), then setting
\(H(Lu)=-q(u)\), eliminates \(q|_U\) and gives

\[
A\cong
M(X,\ker L,q|_{\ker L})
*_kD_{2m-1}^{\,\operatorname{rank}L}
*_kS_{2m}^{\,\dim\operatorname{coker}L}.
\]

The reduced first factor is generator-separated and Theorem 32.1 applies;
the disk and top-sphere multiplicities are free. Profile additivity again
gives ambient factor heredity.

As a regression only, the complete triangular action over \(\mathbf F_2\) on
weights \(\{3,5,6\}\), dimensions at most two in each weight and total at most
five, gives 25 profiles, 1,526 square-zero differentials, 96 strict orbits,
78 decomposable orbits, 241 stabilization maps, and zero factorization
ambiguities or cancellation collisions. Two independent implementations
agree. These finite numbers do not prove either arbitrary-field theorem.

**Status: Proved and independently audited (R045/R046). Importance 5/5;
relevance 4/5.**

## 33. Historical R047 and corrected rank-zero group layers

Let

\[
X=\Gamma^3(V),\qquad H=GL(V),\qquad
G_0=GL(V)\times\mathbb G_m,
\]

where \(H\) acts effectively by
\(h\star T=\det(h)^{-1}h^{\otimes3}T\), while the
translation-rigidified linear action is
\((g,s)T=s g^{\otimes3}T\). The homomorphism

\[
\Phi_0:G_0\longrightarrow H,\qquad
\Phi_0(g,s)=s\det(g)g
\]

has central kernel

\[
K=\{(rI_2,r^{-3}):r\in\mathbb G_m\}\simeq\mathbb G_m
\]

and section \(M\mapsto(M,\det(M)^{-1})\). Therefore, as group schemes and
quotient stacks,

\[
\boxed{
\underline{\operatorname{Stab}}_{G_0}(T)
\simeq K\times\underline{\operatorname{Stab}}_H(T),\qquad
[X/G_0]\simeq[X/H]\times BK.}
\]

These product formulas belong only to the translation-rigidified linear
group.  R047 formerly mislabeled (G_0) as the full DG automorphism group;
that full-group claim is preserved here as a historical error and is
superseded by R052.

Indeed, degree-two generator changes also allow arbitrary quadratic
translations.  Put

\[
T_2=V^{\otimes2}\simeq\mathbb G_a^4,\qquad
\widetilde G=T_2\rtimes G_0.
\]

With the convention (v\mapsto Pv, z\mapsto s^{-1}z+h), conjugation is

\[
(P,s)\cdot h=sP^{\otimes2}h.
\]

Consequently the central linear kernel
\(K=\{(tI_2,t^{-3})\}\) acts on \(T_2\) with weight \(-1\).  Thus

\[
N=T_2\rtimes K
\]

is noncentral, and the full quotient map

\[
[X/\widetilde G]\longrightarrow[X/H]
\]

is a relative \(BN\)-gerbe rather than a direct product.  For every tensor,

\[
\boxed{
\underline{\operatorname{Stab}}_{\widetilde G}(T)
=T_2\rtimes
\bigl(K\times\underline{\operatorname{Stab}}_H(T)\bigr).}
\]

In characteristic two, the twisted Delone--Faddeev correspondence identifies
the effective stabilizer with the automorphism group scheme of the associated
three-dimensional commutative unital algebra. The six strict families have:

- \(GL_2\) for the square-zero local algebra;
- the smooth two-dimensional group \(t\mapsto st+ut^2\) for \(k[t]/(t^3)\);
- the one-dimensional nonreduced group scheme
  \(\mathcal D_2=\operatorname{Spec}k[r,s,s^{-1}]/(r^2)\) for
  \(k\times k[\epsilon]/(\epsilon^2)\); its reduced group is
  \(\mathbb G_m\), while its Lie algebra has dimension two, so it is
  non-smooth;
- the constant finite-etale \(S_3\) for \(k^3\);
- a rank-six finite-etale \(S_3\)-form for \(k\times L\) when \(L/k\) is
  separable quadratic, and the explicit non-smooth purely inseparable form
  when \(L/k\) is radicial quadratic;
- a rank-six finite-etale \(S_3\)-form for every cubic field \(E/k\).

The separable quadratic row requires scheme-level care:

\[
\underline{\operatorname{Aut}}_{k\text{-alg}}(k\times L)
\text{ has geometric rank }6,
\]

although its \(k\)-point group is only \(C_2\). This distinction was a real
P1 error found by the independent audit; after correction, an
\(\mathbf F_4\) base-change regression sees the stabilizer jump from two
rational points to all six permutations.

In characteristic three, for
\(T=(A,B,C,D)\) and
\(h=\left(\begin{smallmatrix}x&y\\z&w\end{smallmatrix}\right)\),
\(\delta=xw-yz\), the four displayed fixed-point equations in the frozen
package define the stabilizer functor over every test algebra. They give all
strict normal forms. In particular, for
\(r_\kappa=(1,0,\kappa,0)\), \(\kappa\ne0\),

\[
\boxed{
\mathcal O(\mathcal S_\kappa)
=k[x,x^{-1},z]/
\bigl(z^3,z^2-\kappa x^2(x^2-1)\bigr).}
\]

This stabilizer is finite flat of rank six, has Lie dimension one, reduced
part \(\mu_2\), and is non-smooth and nonreduced. The imperfect-field
nonrational forms \((1,B,C,t)\), \(t\notin k^3\), likewise have exact Lie
dimension one and finite-flat rank-six nonreduced stabilizers with geometric
reduced part \(\mu_2\), even when their effective \(k\)-point stabilizer is
trivial.

The characteristic-two and characteristic-three tables above are effective
\(H\)-inertia tables and remain valid.  Their translation-rigidified and full
versions are obtained from the two displayed product/semidirect formulas.
Every full stabilizer contains the normal unipotent subgroup
(T_2\simeq\mathbb G_a^4), so the full affine stack is neither good nor
adequate and every nonempty full semistable stack is not good.  R053 supplies
the stronger non-adequacy result for all full semistable loci.

This completes the corrected pointwise small-characteristic inertia in the
stated rank-zero normal forms.  It does not classify all descent-isomorphism
types of the nonrational characteristic-three rank-six group schemes.

**Status: R047 retained for its effective \(H\)-inertia and \(G_0\) central
split; its former full-DG central/product layer is superseded by R052.
Importance 5/5; relevance 5/5.**

## 34. The complete fixed-\(n\) three-layer family for \(m\ge3\)

Fix a field \(k\), integers \(m\ge3\) and \(n\ge2\), and let

\[
V=X\oplus Z\oplus Y,
\qquad |X|=m,\quad |Z|=nm-1,\quad |Y|=nm.
\]

For a connected cochain tensor DG algebra \(A=(T(V),d)\), weight arithmetic
gives

\[
dX=dY=0,
\qquad dZ=L(Z)+q(Z),
\]

with \(L:Z\to Y\) and \(q:Z\to X^{\otimes n}\).  The hypothesis \(m\ge3\)
is used exactly to exclude words of weight \(nm+1\): a word containing \(Z\)
and another generator has weight at least \(nm+m-1>nm+1\).

Every graded algebra isomorphism is uniquely triangular:

\[
X\mapsto PX,
\qquad Z\mapsto QZ,
\qquad Y\mapsto RY+H(Y),
\]

where \(P,Q,R\) are invertible and
\(H:Y\to X^{\otimes n}\).  The exact action on differential parameters is

\[
L'=RLQ^{-1},
\qquad
q'=P^{\otimes n}qQ^{-1}+HLQ^{-1}.
\]

Put \(K=\ker L\), \(r=\operatorname{rank}L\), and
\(c=\dim\operatorname{coker}L\).  Splitting \(Z=K\oplus U\) and
\(Y=L(U)\oplus C\), then choosing \(H(Lu)=-q(u)\), removes \(q|_U\).
Consequently the complete strict isomorphism invariant and normal form are

\[
\boxed{
\bigl[(X,K,q|_K)\bigr],\quad r,\quad c,
}
\]

and

\[
\boxed{
A\cong
M(X,K,q|_K)*_kD_{nm-1}^{\,r}*_kS_{nm}^{\,c}.
}
\]

The reduced support \(\{m,nm-1\}\) is generator-separated, so the finite
colored-multioperator centroid/Fitting theorem gives Krull--Schmidt for the
reduced part; the disk and sphere multiplicities are independent free
factors.  Moreover, if an object in this support family is factored in the
full finite positive-weight tensor-DG category, additivity of the
indecomposable quotient forces every factor back into the same family.
Thus the isoclass monoid is free commutative on its indecomposable classes.

The quantifiers are essential.  For each **fixed pair** \((m,n)\), if

\[
A,B,C\in\mathfrak F_{m,n}
\quad\text{and}\quad
A*_kC\cong B*_kC,
\]

then \(A\cong B\).  Here “ambient” means only that factors of a family object
may first be sought in the whole weighted category and then return to the
family.  It does not permit an arbitrary common factor \(C\) outside
\(\mathfrak F_{m,n}\), nor does it combine different values of \(n\) into one
cancellation statement.

The finite regression over \(\mathbf F_2\) at \((m,n)=(3,3)\), with
coordinate dimensions at most two and total dimension at most four, has
22 profiles, 66,374 square-zero differentials, 2,074 strict orbits,
1,938 atomic and 136 decomposable orbits, 350 stabilization fibers, and no
atomic-multiset ambiguity or cancellation collision.  A second literal
ordered-word implementation agrees exactly.  These numbers test the action
and factorization code; the arbitrary-field theorem is the preceding
weight, elimination, and Krull--Schmidt argument.

The frozen R048 theorem excludes \(m=2\) because its displayed two-layer
normal form omits \(XZ\) and \(ZX\) terms.  Section 35 supplies the larger
residual datum and solves that boundary; it does not retroactively change the
scope or proof of R048.

**Status: Proved and independently audited (R048). Importance 5/5;
relevance 4/5.**

## 35. The \(m=2\) boundary: homology residual datum and cancellation

Fix a field \(k\) and one integer \(n\ge2\).  Write

\[
|X|=2,\qquad |Z|=2n-1,\qquad |Y|=2n.
\]

The complete parameterization is

\[
dX=C,
\qquad dZ=L+Q,
\qquad dY=A+B,
\]

where \(C:X\to Z\) can be nonzero only when \(n=2\),
\(L:Z\to Y\), \(Q:Z\to X^{\otimes n}\),
\(A:Y\to X\otimes Z\), and \(B:Y\to Z\otimes X\).  For \(n\ge3\), the
complete square-zero equations are

\[
AL=BL=0,
\qquad
(\operatorname{id}_X\otimes L)A=0,
\qquad
(L\otimes\operatorname{id}_X)B=0,
\]

\[
(\operatorname{id}_X\otimes Q)A
+(Q\otimes\operatorname{id}_X)B=0.
\]

At \(n=2\), the preceding stable-range list is replaced by the following
complete system:

\[
LC=QC=0,
\]

\[
AL+(\operatorname{id}_X\otimes C)Q=0,
\qquad
BL+(C\otimes\operatorname{id}_X)Q=0,
\]

\[
(C\otimes\operatorname{id}_Z)A
-(\operatorname{id}_Z\otimes C)B=0.
\]

\[
(\operatorname{id}_X\otimes L)A=0,
\qquad
(L\otimes\operatorname{id}_X)B=0,
\]

\[
(\operatorname{id}_X\otimes Q)A
+(Q\otimes\operatorname{id}_X)B=0.
\]

The last minus sign is a genuine arbitrary-characteristic Leibniz sign.  The
graded triangular isomorphism still has

\[
X\mapsto PX,
\qquad Z\mapsto SZ,
\qquad Y\mapsto RY+H(Y),
\quad H:Y\to X^{\otimes n},
\]

For every \(n\ge2\),

\[
L'=RLS^{-1},
\qquad
Q'=(P^{\otimes n}Q+HL)S^{-1}.
\]

When \(n\ge3\),

\[
A'=(P\otimes S)AR^{-1},
\qquad
B'=(S\otimes P)BR^{-1}.
\]

At \(n=2\),

\[
C'=SCP^{-1},
\]

\[
A'=\bigl((P\otimes S)A
-(\operatorname{id}_X\otimes C')H\bigr)R^{-1},
\]

\[
B'=\bigl((S\otimes P)B
-(C'\otimes\operatorname{id}_X)H\bigr)R^{-1}.
\]

Thus for \(n=2\) the same \(H\) simultaneously changes \(Q,A,B\); omitting
these coupled correction terms gives a false orbit relation.

The linear part is the complex

\[
X\xrightarrow{C}Z\xrightarrow{L}Y.
\]

Set

\[
H_2=\ker C,
\qquad H_3=\ker L/\operatorname{im}C,
\qquad H_4=\operatorname{coker}L,
\]

and let \(r_2=\operatorname{rank}C\),
\(r_3=\operatorname{rank}L\).  The nonlinear terms descend intrinsically to

\[
q:H_3\to H_2^{\otimes n},
\qquad
a:H_4\to H_2\otimes H_3,
\qquad
b:H_4\to H_3\otimes H_2,
\]

subject only to

\[
\boxed{
(\operatorname{id}_{H_2}\otimes q)a
+(q\otimes\operatorname{id}_{H_2})b=0.
}
\]

Simultaneous triangular elimination splits both contractible parts and gives

\[
\boxed{
A\cong
D_2^{\,r_2}*_kD_{2n-1}^{\,r_3}
*_kN_n(H_2,H_3,H_4;q,a,b),
}
\]

with \(r_2=0\) for \(n\ge3\).  Hence the complete strict invariant is

\[
\boxed{
r_2,\quad r_3,\quad
\bigl[(H_2,H_3,H_4;q,a,b)\bigr].
}
\]

After finite duality, the reduced part is a finite three-colored
nonsymmetric multioperator datum.  Its pure-block decompositions are exactly
DG free-product decompositions, and the finite centroid/Fitting argument
gives a unique multiset of indecomposable colored ideals.  The remaining
triangular unipotent stabilizer acts trivially on the reduced isomorphism
class; therefore it does not spoil factor uniqueness.  The family is closed
under factors found in the full weighted category.

Accordingly, for one **fixed \(n\)** and

\[
A,B,C\in\mathfrak B_n,
\qquad A*_kC\cong B*_kC,
\]

one has \(A\cong B\).  As in Section 34, “ambient” describes the scope of the
factor search, not permission to cancel a common factor outside
\(\mathfrak B_n\).  The conclusion is precisely why the implication

\[
\text{old normal form fails}
\;\Longrightarrow\;
\text{cancellation fails}
\]

is false: the missing \(XZ/ZX\) coordinates survive as \(a,b\) in the
correct residual datum and remain governed by Krull--Schmidt.

For the scalar profile
\(\dim X=\dim Z=\dim Y=1\) over \(\mathbf F_2\), the stable range
\(n\ge3\) has 8 square-zero parameter points and exactly 7 strict orbits;
the corner \(n=2\) has 10 square-zero points and exactly 8 strict orbits.
Primary coordinate enumeration and an independent literal-word chain-map
verifier agree, including atomic/decomposable labels.  The computation is a
finite regression only; the arbitrary-field and arbitrary-dimension theorem
comes from the signed equations, homology reduction, and colored
Krull--Schmidt proof.

Together, R048 and R049 solve Q002 for every fixed three-layer support
\(\{m,nm-1,nm\}\) with \(m\ge2,n\ge2\).  Q002 remains open for general
weighted supports outside these and the earlier standard, linearizable, and
generator-separated families.

**Status: Proved and independently audited (R049). Importance 5/5;
relevance 4/5.**

## 36. Arbitrary-coefficient Koszul sparse derivations in Lean

Let `Letter` be an arbitrary type equipped with a parity map
\(p:\operatorname{Letter}\to\mathbf Z/2\).  Natural generator degrees are
included through the checked bridge `natParity`.  Let \(R\) satisfy the
explicit commutative-ring interface `CoeffRing R`, and let
`Poly R Letter` be the finite sparse list of coefficient/word terms, with
equality interpreted coefficientwise after summing duplicate words.
The coefficientwise predicates and the generator-to-global square-zero
theorems are stated with the explicit typeclass hypothesis
`[DecidableEq Letter]`.  For an otherwise arbitrary `Letter`, a caller may
enter a `classical` section and install `Classical.decEq Letter`; the
certificate does not silently erase this hypothesis.

For an arbitrary finite sparse generator map

\[
\delta:\operatorname{Letter}\longrightarrow
\operatorname{Poly}(R,\operatorname{Letter}),
\]

the recursive word differential satisfies the signed Koszul identity

\[
d(uv)=d(u)v+(-1)^{|u|}u\,d(v).
\]

The polynomial extension applies the sign term by term, so the same identity
holds coefficientwise for arbitrary finite, possibly inhomogeneous sparse
polynomials.  If every word in \(\delta(a)\) has parity \(p(a)+1\), then the
extension is odd homogeneous.  Under this necessary hypothesis, Lean proves
the second-Leibniz identity

\[
\boxed{d^2(uv)=d^2(u)v+u\,d^2(v).}
\]

The two middle terms have coefficients \((-1)^{|u|+1}\) and
\((-1)^{|u|}\), so they cancel by the additive-inverse law over an arbitrary
characteristic.  Word induction and finite-support reindexing then give

\[
\left.d^2\right|_{\operatorname{Letter}}=0
\quad\Longrightarrow\quad
d^2=0
\]

on every word and every finite sparse polynomial.

The certificate is deliberately a raw sparse-word theorem.  It does not
construct a quotient type identifying coefficientwise-equal lists, prove the
tensor algebra's categorical universal property, formalize the DG category or
ambient conjugation, import Mathlib's ring hierarchy, treat infinite series,
or formalize the 80-orbit quotient.  `#print axioms` records exactly
`propext` and `Quot.sound` for the core Leibniz theorems and additionally
`Classical.choice` for the final all-polynomial theorem; there is no
project-defined axiom declaration.

**Status: Lean-verified by a two-stage Lean 4.31 quoted-import audit (R050).
Importance 5/5; relevance 5/5.**  Frozen manifest SHA256:
`f2c5ce1feef2ef76968bd2c51ba661ced8bcd866d8ffaa55d168b96fdcb4f5a4`.

## 37. Isolated Rethlas Session-8 workflow audit

Rethlas here denotes the repository's generation/verification workflow.  Its
generation and verification agents were both configured with the underlying
model `gpt-5.6-sol` at maximum reasoning effort; no standalone model named
Rethlas is claimed.

The isolated workflow produced four accepted verifier records:

| purpose | run ID | statement SHA256 | proof SHA256 | verdict / findings |
|---|---|---|---|---|
| R048 frozen source | `20260826T003221Z_f70e91ea3d41` | `f70e91ea3d4101d72c28ae87d31fe81868aeea7b8f868751ec89eb4accaa3991` | `d1374f4cf636fd84ca402082651d8166f17dd9db959aee56d64cb54697084454` | `correct`; 0 critical, 0 gaps |
| R049 frozen source | `20260826T003259Z_d65a71d06a1d` | `d65a71d06a1d467aa9df1cb3c6fc37cce81b28cc859f83107a97d952a8957b9c` | `17f4d37e7e0692bb7147ea139a4b341003621b95fe6fe5f7b79308630b4b27ea` | `correct`; 0 critical, 0 gaps |
| R049 clean generated blueprint | `20260826T005259Z_8376915ca7be` | `8376915ca7be06906b050a078713f2f94edd6bddf2d6eba7aa298c76433a2b0e` | `079deab3985d3cc90f81eeffaf85602fb7031fd53a0a84bf3a506e25e0b5d7fa` | `correct`; 0 critical, 0 gaps |
| R048 TeX-clean generated blueprint | `20260826T005705Z_f70e91ea3d41` | `f70e91ea3d4101d72c28ae87d31fe81868aeea7b8f868751ec89eb4accaa3991` | `b6afdc8996a9e6670b0339f83360d5ccb15db8d06e3159f85e1685edccc0bac7` | `correct`; 0 critical, 0 gaps |

Three Windows engineering runs failed before producing any mathematical
verdict and were excluded.  The native R048 generated blueprint also had 11
bare TeX command tokens; its automatic verdict was excluded, the original was
preserved, and only the clean rerun was accepted.  Generation blueprints and
verifier JSON files live under different output contracts and are bound by
the complete statement/proof hashes above.

The same audit added two exact reduced-tensor regressions over
\(\mathbf F_2\).  It distinguishes the injective quotient layer, where the
domain is first replaced by \(K/\ker q\), from the full fixed original
\(\dim K=2\) problem:

| tensor order / \(\dim X\) | injective image-rank 2: orbits / decomposable | fixed \(\dim K=2\): orbits / decomposable |
|---|---:|---:|
| 2 / 3 | 322 / 14 | 334 / 26 |
| 3 / 2 | 1,884 / 1 | 1,936 / 53 |

All four windows have zero Krull--Schmidt atom-multiset ambiguity.  Additional
non-scalar R049 stress profiles `(2,1,1)`, `(1,2,1)`, and `(1,1,2)` have
respectively 74/13, 64/15, and 30/9 states/orbits under the complete triangular
groups; this is finite pressure evidence, not an arbitrary-field proof.

**Status: Verified, final isolated audit ACCEPT with P0=P1=P2=P3=0 (R051).
Importance 4/5; relevance 4/5.**  Audit manifest SHA256:
`1398ee6e2ff0d4c69bfb46aa528d643df0815ccea4d5abec9dcf6366b57acdf0`.

## 38. Correct full-DG rank-zero inertia

For \(X=\Gamma^3(V)\), the three group layers are

\[
H=GL(V),\qquad
G_0=GL(V)\times\mathbb G_m,\qquad
\widetilde G=T_2\rtimes G_0,\qquad
T_2=V^{\otimes2}\simeq\mathbb G_a^4.
\]

The first acts effectively by
\(h\star T=\det(h)^{-1}h^{\otimes3}T\).  The split map

\[
\Phi_0(P,s)=s\det(P)P:G_0\longrightarrow H
\]

has central kernel

\[
K=\{(tI_2,t^{-3})\}\simeq\mathbb G_m,
\]

so \(G_0\simeq K\times H\).  However, conjugation on quadratic translations
is

\[
(P,s)\cdot h=sP^{\otimes2}h,
\]

and \(K\) acts with weight \(-1\).  Hence the full ineffective kernel is

\[
N=T_2\rtimes K,
\]

not \(T_2\times K\), and

\[
\boxed{
[X/\widetilde G]\longrightarrow[X/H]
\text{ is a relative }BN\text{-gerbe}.}
\]

The exact inertia formulas are

\[
\underline{\operatorname{Stab}}_{G_0}(T)
=K\times\underline{\operatorname{Stab}}_H(T),
\]

\[
\boxed{
\underline{\operatorname{Stab}}_{\widetilde G}(T)
=T_2\rtimes
\bigl(K\times\underline{\operatorname{Stab}}_H(T)\bigr).}
\]

The effective \(H\)-stabilizer tables in characteristics two and three are
unchanged: they include the nonreduced dual-number group, rank-six finite
étale forms, and the rank-six non-smooth characteristic-three forms with Lie
dimension one.  Adding \(T_2\) recovers the full inertia without altering the
strict orbit set.

Every full stabilizer contains the smooth connected normal unipotent subgroup
\(T_2\).  Therefore the full affine quotient is neither good nor adequate in
any characteristic, and every nonempty full semistable stack is not good.
Section 39 proves the stronger non-adequacy statement for all full semistable
loci.  This explicitly supersedes R047's former full-group central/product
claim while preserving its effective tables and \(G_0\) split.

**Status: Proved by primary and independent v2 replays (R052). Importance
5/5; relevance 5/5.**  Frozen manifest SHA256:
`6d94e0251154ee2a42c3e81b7ccb08d37c48aa397ae190cd6db76f6645a46653`.

## 39. Rank-zero affine and projective moduli boundary

Continue with \(X=\Gamma^3(k^2)\) and the effective twisted group
\(H=GL_2\).  Since a scalar \(tI_2\) acts on \(X\) with ordinary weight one,
every positive-degree \(H\)-invariant vanishes.  Thus, over every field,

\[
\boxed{k[X]^H=k.}
\]

The reductive groups \(H\) and \(G_0\) are geometrically reductive in every
characteristic, but linearly reductive only in characteristic zero.  Hence
their affine quotient stacks are adequate in every characteristic and good
exactly in characteristic zero.  By contrast, \(T_2\subset\widetilde G\)
gives a nontrivial normal unipotent radical in every full stabilizer.  The full
DG affine stack and every full semistable stack are neither good nor adequate.

For the effective and translation-rigidified affine stacks, the adequate
quotient is a point and identifies geometric points whose orbit closures
meet.  If either had a locally separated algebraic-space coarse target,
adequate-moduli universality would force its coarse map to factor through
that point, contradicting the existence of distinct geometric isomorphism
classes.

The full stack requires a different argument because it is not adequate.
Write

\[
\pi:[X/\widetilde G]\longrightarrow[X/H]
\]

for the relative \(BN\)-gerbe of Section 38.  For every algebraic space
\(Z\), precomposition with \(\pi\) induces a bijection on isomorphism
classes of morphisms

\[
\operatorname{Hom}([X/H],Z)
\xrightarrow{\ \sim\ }
\operatorname{Hom}([X/\widetilde G],Z).
\]

Indeed, fppf-locally the gerbe has an object, any two such objects are
locally isomorphic, and the \(0\)-truncated fppf sheaf \(Z\) turns this
local equality into unique descent.  The gerbe also changes only
automorphisms, not geometric isomorphism classes.  Hence a locally separated
coarse algebraic space for \([X/\widetilde G]\) would descend uniquely and,
by the universal property plus the geometric-point condition, become a
locally separated coarse algebraic space for \([X/H]\), which was just ruled
out.  Therefore none of the three affine stacks has a locally separated
coarse moduli space.  This conclusion does not rule out an arbitrary
non-locally-separated target.

Deleting the origin and quotienting the scalar center gives

\[
\boxed{[X^\times/H]\simeq
[\mathbf P(X)/\operatorname{PGL}_2].}
\]

In divided coordinates \(T=(A,B,C,D)\), the full
\(\operatorname{SL}_2\)-invariant rings are

\[
k[X]^{SL_2}=
\begin{cases}
k[\Delta],&\operatorname{char}k\ne2,3,\\
k[J],\quad J=AD+BC,\ \Delta=J^2,&\operatorname{char}k=2,\\
k[F],\quad F=AC^3+B^3D+A^2D^2,&\operatorname{char}k=3.
\end{cases}
\]

The characteristic-two and characteristic-three semi-invariance laws are

\[
J(h\star T)=\det(h)J(T),
\qquad
F(h\star T)=\det(h)^2F(T).
\]

The all-degree proof uses a homogeneous generic fiber, determinant adjustment,
faithfully flat ideal contraction, and equalizer descent; finite-degree
computations are regressions only.  Each invariant ring is generated by one
positive-degree element, so every corresponding `Proj` is
\(\operatorname{Spec}k\).  This point records GIT closure equivalence and does
not erase strict rational-orbit splitting or stack inertia.

The effective rigidified semistable homogeneous stacks have the following
geometric descriptions:

| characteristic | semistable invariant | stack | status over a point |
|---|---|---|---|
| \(0\) or \(p>3\) | \(\Delta\ne0\) | \(BS_3\) | good and adequate |
| \(2\) | \(J\ne0\) | \(BS_3\) | adequate, not good |
| \(3\) | \(F\ne0\) | \(B(\mu_3\rtimes\mu_2)\) | good and adequate |

In characteristic three the connected rank-three subgroup is multiplicative
\(\mu_3\), not \(\alpha_3\); the finite stabilizer is locally well-split and
linearly reductive.  The \(G_0\)-rigidified stack carries the additional
central \(B\mathbb G_m\) factor and has the same good/adequate status.  The
full stack instead retains \(N\) and is never good or adequate.

At the R053 freeze, an unrestricted non-locally-separated coarse target, the
best global gluing of unstable strata, complete gerbe descent for nonrational
characteristic-three stabilizer forms, and coproduct functoriality were still
open.  Section 44 (R058) later closes the first two: every
algebraic-space-valued map is constant, no coarse target exists, and no
two-point semistable/unstable gluing is possible.  Explicit descent data and
coproduct compatibility remain open.  The primary-source boundary uses
Alper's good- and adequate-moduli papers, Abramovich--Olsson--Vistoli, and its
corrigendum.

**Status: Proved, symbolically and computationally regressed, and
primary-source audited (R053). Importance 5/5; relevance 5/5.**  Frozen
manifest SHA256:
`764931e2320426c582ae8e239f11d5704429e2956709e27118392c9300f9c0ee`.

## 40. An 83-profile general cancellation window over \(\mathbf F_2\)

Two profile strata are exhausted under strict DG isomorphism:

1. all generators have weights in \(\{2,3,4,5\}\), total generator count is at
   most four, and the differential parameter dimension is at most 16;
2. exactly one generator has weight one, total generator count is at most
   three, all other weights lie in \(\{2,3,4,5\}\), and the parameter dimension
   is at most 20.

The union is closed under all 767 proper-subprofile checks.  The only profile
in the first ambient box excluded by the bit cutoff is `(2,2,2,5)`, with 27
parameters; it is not sampled and no conclusion is made about it.

The exact totals are:

| quantity | value |
|---|---:|
| nonempty profiles | 83 |
| raw derivations | 1,233,732 |
| square-zero differentials | 87,647 |
| strict orbits | 7,181 |
| atomic / decomposable orbits | 6,687 / 494 |
| decomposition witness rows | 739 |
| ambiguous atomic multisets | 0 |
| fixed-common-factor maps | 910 |
| source-class evaluations | 1,458 |
| cancellation collisions | 0 |

For each weight \(w\), the implementation uses the complete triangular group
with order

\[
\prod_w|GL_{m_w}(\mathbf F_2)|\,
2^{m_w(a_w-m_w)}.
\]

The independent implementation directly enumerates every invertible block and
every decomposable shift, rather than importing the primary elementary-group
closure.  Thus nonlinear changes are not omitted.  For example, profile
`(2,4,5)` includes \(b\mapsto b+a^2\), identifying
\(dc=ab\) with \(dc=ab+a^3\).

Because indecomposable quotients add under coproduct, every factor profile is
a proper subprofile.  The enumeration embeds every ordered profile split,
computes its orbit under the full target group, recursively records atomic
multisets, and then checks each fixed common-factor map.  The quantified
conclusion is only:

\[
[A]\longmapsto[A*_{\mathbf F_2}C]
\]

is injective for each enumerated profile split and each enumerated fixed
factor \(C\).  It is not a theorem for an arbitrary external common factor or
an unenumerated profile.

Two smallest genuinely new supports have explicit representatives.  In
profile `(2,3,5)`, the unique atomic orbit is

\[
da=db=0,\qquad dc=a^3+b^2.
\]

In profile `(2,4,5)`, four atomic representatives are

\[
dc=ab,\qquad dc=ba,\qquad dc=ab+ba,
\qquad dc=a^3+ab+ba,
\]

with the other generator differentials zero.

The independent checker verifies all 7,181 nonempty orbit records, all 739
witness rows, all 910 stabilization rows, and all 1,458 evaluations.  Its
canonical round-trip comparison hash is
`c32312dcb732fb1525ceb3ddc51d8f8165a506926781aae34f110f3539528f14`.
The finite window does not cover `(2,2,2,5)`, profiles with two or more
degree-one generators, four-generator degree-one profiles, weights above five,
other fields, or weaker equivalences.  Profile `(1,1,3)` is not recomputed
here; its independent R028 package already checks 17 finite stabilization
maps and is not a dependency of this window.

**Status: Fully enumerated and independently audited, final ACCEPT with
P0=P1=P2=P3=0 (R054). Importance 4/5; relevance 4/5.**  Frozen manifest
SHA256:
`f503905d15e90bd14ce8cc0834a97580426ded932be664b9b9ca17bef90e2c56`.

## 41. The complete \(\mathbf F_2\) profile \((2,2,2,5)\) orbit census

Let

\[
A_\tau=T(V\oplus\mathbf F_2z),\qquad
\dim V=3,\quad |V|=2,\quad |z|=5.
\]

Weight considerations force

\[
d(V)=0,\qquad d(z)=\tau\in V^{\otimes3}.
\]

Every tensor \(\tau\) is square-zero.  There is no decomposable correction in
weight two or five, and \(\mathbf F_2^\times=\{1\}\), so the complete graded
automorphism group is \(GL(V)\) and

\[
A_\tau\simeq A_{\tau'}
\quad\Longleftrightarrow\quad
\tau'=P^{\otimes3}\tau
\text{ for some }P\in GL_3(\mathbf F_2).
\]

Thus the strict classification set is exactly

\[
(\mathbf F_2^3)^{\otimes3}/GL_3(\mathbf F_2).
\]

Burnside's lemma gives fixed-space dimensions \(27,14,9,7,6\) on the
elements of orders \(1,2,3,4,7\), whose multiplicities are respectively
\(1,21,56,42,48\).  Hence

\[
\sum_g|\operatorname{Fix}(g)|=134{,}598{,}912,
\qquad
\#\bigl(V^{\otimes3}/GL_3(2)\bigr)=801{,}184.
\]

The complete orbit-size histogram is

| orbit size | 1 | 7 | 8 | 14 | 21 | 24 | 28 | 42 | 56 | 84 | 168 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| orbit count | 2 | 4 | 2 | 2 | 26 | 20 | 26 | 146 | 236 | 3,862 | 796,858 |

For \(\tau\in V^{\otimes3}\), let \(E(\tau)\) be the sum of the three
flattening images.  It is the smallest subspace \(U\subset V\) such that
\(\tau\in U^{\otimes3}\).  Consequently

\[
A_\tau\text{ is coproduct-decomposable}
\quad\Longleftrightarrow\quad
\dim E(\tau)<3,
\]

and a complement to \(E(\tau)\) splits off exactly
\(3-\dim E(\tau)\) degree-two sphere factors.  The essential-support orbit
counts are

| \(\dim E(\tau)\) | 0 | 1 | 2 | 3 |
|---:|---:|---:|---:|---:|
| strict orbits | 1 | 1 | 50 | 801,132 |

so there are exactly 52 decomposable and 801,132 atomic classes.  The same
tensor may be read as a two-color minimal \(A_\infty\) datum with a
three-dimensional input space and one-dimensional output, with only
\(m_3\) nonzero.  It is not a classification of ordinary three-dimensional
associative algebras and not a \(GL_3^3\) tensor problem.

The primary implementation scans all \(2^{27}\) tensors.  The independent
implementation instead reconstructs the complete histogram from the 179
subgroups of \(GL_3(2)\), checks the support-two layer directly, and verifies
all manifest bindings.  The package records a canonical orbit-record stream
hash but intentionally saves no queryable 801,184-row representative table.
Its six capped degree-two-sphere stabilization maps contain 59 source-class
evaluations and zero collisions.  Since support \(\{2,5\}\) is
generator-separated, R045 already proves ambient Krull--Schmidt and
cancellation for the full support family; this census is a new 27-bit exact
classification and regression, not a new solution of general Q002.

**Status: Structural theorem and complete census independently verified,
final ACCEPT with P0=P1=P2=P3=0 (R055). Importance 5/5; relevance 4/5.**
Frozen manifest SHA256:
`072e75553da71ac3b27b5e04c3789489f2d0f11dcb64c3051102f736e4051596`.

## 42. Quotient tensor algebra and universal property in Lean

Let a finite sparse polynomial be a list of coefficient-word pairs, and write

\[
p\sim q\quad\Longleftrightarrow\quad
\operatorname{coeff}_w(p)=\operatorname{coeff}_w(q)
\text{ for every word }w.
\]

R056 constructs the quotient `TensorQuot R Letter` by this setoid in Lean
4.31 Core.  It proves that the coefficient kernel is a two-sided ideal for
word convolution, so zero, addition, negation, multiplication, one, and the
central scalar map all descend.  The quotient satisfies the additive group,
unital associative multiplication, distributivity, and central-scalar laws.

For an explicit target `NCAlgebra R A` and generator map
`gen : Letter -> A`, evaluation respects coefficient equality.  The key
finite-support lemma recursively extracts all occurrences of one word and
shows that a coefficientwise-zero raw polynomial evaluates to zero in every
target.  Therefore evaluation descends, and
`tensorQuot_universal_property` gives the unique `TensorHom` preserving
zero, one, addition, negation, multiplication, scalars, and the chosen
generators.

The R050 odd Koszul derivation descends to `quotientD`.  On the quotient it is
additive and scalar-linear, obeys the signed Leibniz identity, and satisfies

\[
d^2=0\text{ on all quotient elements}
\quad\Longleftarrow\quad
d^2=0\text{ on generators}
\]

under the explicit `OddGeneratorMap` hypothesis.  The converse generator
criterion is also formalized.  Quotient equality is never replaced silently
by raw-list equality; the implementation uses the quotient exactness theorem
where that passage is required.

All statements explicitly carry `[DecidableEq Letter]` and the frozen
`CoeffRing R` interface.  Kernel reports contain only the standard logical
dependencies `propext`, `Classical.choice`, and `Quot.sound` as appropriate.
There are no project-defined axioms, `sorry`, `admit`, `unsafe`, explicit
`opaque`, or Mathlib imports.

The boundary remains important.  This is an explicit Mathlib-free universal
property, not yet a comparison with `FreeAlgebra`, `TensorAlgebra`, standard
`RingHom`/`AlgHom`, a full integer-graded DG category, a coproduct object,
completion, or the finite 80-orbit theorem.

**Status: Lean 4.31 Core verified; independent audit ACCEPT with
P0=P1=P2=0 and linter-only P3 warnings (R056). Importance 5/5; relevance
5/5.**  Frozen manifest SHA256:
`bb541845cb5a8aaf1b98f99666a8bd961b398dd8f6cf0bbfe771548841bd0212`.

## 43. Decidability boundary for connected positive semifree DG algebras

The general 2026 undecidability theorems and this project's strict orbit
problem concern different equivalence relations and different grading
classes.  Manolescu--Rozenblyum prove undecidability of stable tame
isomorphism, quasi-isomorphism, and derived Morita equivalence for general
semifree noncommutative DG algebras.  Their displayed reductions use
degree-zero generators and relations such as a boundary equal to one or
\(d(z)=x-1\).  Rivera's cobar proof again establishes general
quasi-isomorphism/Morita undecidability but explicitly leaves the connected
\(A_0=R\), nonnegative **homological** case open.  Reversing grading turns
that into a nonpositive cochain direction, not this project's positive
cochain class.

For the strict problem there is a positive theorem.

**Proposition.**  Over a finite field, strict degree-preserving DG
isomorphism between any two finitely generated connected positive-weight DG
tensor algebras, whose differentials are given by finite coefficient tables,
is decidable.

Indeed, every homogeneous piece is finite.  Enumerate the finitely many
degree-preserving choices for the generator images and keep only maps inducing
an isomorphism on

\[
Q(A)=A_+/(A_+)^2.
\]

Write the image of a weight-\(n\) generator as

\[
\phi(v)=L_n(v)+P_n(v),
\]

where \(L_n\) is its indecomposable part.  Positivity implies that every
decomposable word of total weight \(n\) uses only generators of smaller
weight.  If every \(L_n\) is invertible, construct the inverse recursively by

\[
\psi(w)=v-\psi(P_n(v)),\qquad v=L_n^{-1}(w).
\]

Thus invertibility on indecomposables is exactly the triangular algebra
isomorphism condition.  Finally, the DG equation need only be checked on the
finite generator set.  The enumeration terminates.

This proposition does not decide stable tame equivalence, quasi-isomorphism,
or derived Morita equivalence, which permit unbounded stabilization or
zigzags.  The literature packet reads arXiv:2605.08122v1,
arXiv:2607.09667v3, and arXiv:1512.03570v1 page by page.  It downloads but
does not yet read arXiv:1612.04801v5 or arXiv:1910.08455v4.  For Anick 1985,
only official title/venue metadata was verified; the official page has no
abstract, the attempted author-upload download returned HTTP 403, and the
specific theorem description remains a secondary-source lead.  It is not
used as evidence for a connected associative-DGA undecidability claim.

**Status: Proposition proved and literature boundary independently audited,
final ACCEPT (R057). Importance 5/5; relevance 5/5.**  Frozen manifest
SHA256:
`dec295ec4bf122ed35a5036af0fec240ecdee44818597d7bf5ebe0a8969a7371`.

## 44. Unrestricted rank-zero categorical quotient and descent boundary

Let a finite-type affine group scheme \(Q\) act on a finite-type algebraic
space \(Y\), with \([Y/Q]\) locally noetherian.  Suppose a one-parameter
subgroup \(\lambda:\mathbb G_m\to Q\) extends to an
\(\mathbb A^1\)-monoid action contracting all of \(Y\) to one \(k\)-point.
Then

\[
[Y/Q]\longrightarrow\operatorname{Spec}k
\]

is categorical for morphisms to every algebraic space, without a separated,
locally separated, quasi-separated, or affine-diagonal hypothesis on the
target.

The proof uses \(\Theta=[\mathbb A^1/\mathbb G_m]\).  The projection
\(\Theta\times Y\to Y\) is the relevant flat base change of a good moduli
space and is universal for algebraic-space targets.  The monoid action gives
an equivariant morphism \(\Theta\times Y\to[Y/Q]\).  Comparing its zero and
one sections shows that the pullback of any map \([Y/Q]\to Z\) to the atlas
\(Y\) is constant; zero-truncated fppf descent then makes the original map
constant and unique.

For \(X=\Gamma^3(k^2)\), the scalar one-parameter subgroups of the effective
group \(H\), the rigidified group \(G_0\), and the full DG group
\(\widetilde G\) all act on \(X\) with weight one.  Hence, for every
algebraic space \(Z\),

\[
\operatorname{Hom}(\operatorname{Spec}k,Z)
\simeq\operatorname{Hom}([X/H],Z)
\simeq\operatorname{Hom}([X/G_0],Z)
\simeq\operatorname{Hom}([X/\widetilde G],Z).
\]

All three categorical quotients are therefore a point in every
characteristic.  None is a coarse moduli space: over an algebraic closure,
zero and every nonzero tensor are distinct geometric isomorphism classes, but
every algebraic-space-valued morphism identifies them.  This closes the
non-locally-separated loophole left in R053.

More generally, if \(\mathcal E\to\mathcal Y\) is an fppf gerbe, pullback
induces a bijection

\[
\operatorname{Hom}(\mathcal Y,Z)
\xrightarrow{\sim}
\operatorname{Hom}(\mathcal E,Z)
\]

for every algebraic space \(Z\).  Applied to the relative \(BN\)-gerbe, this
explains why rigidification changes inertia and good/adequate behavior but not
algebraic-space-valued functors.

The exact moduli boundary is now:

1. effective and rigidified affine and unstable/nullcone stacks have an
   adequate point in every characteristic and a good point in characteristic
   zero;
2. full affine, full unstable, and full semistable stacks admit no adequate or
   good moduli map, because a closed stabilizer retains the nontrivial normal
   unipotent subgroup \(W\simeq\mathbb G_a^4\);
3. the rigidified semistable stack is the classifying stack of the finite
   stabilizer recorded in R053;
4. semistable and unstable pieces cannot be sent to two different
   algebraic-space points.  The same scalar degeneration shows that the
   semistable inclusion fails the required saturated/Theta-surjective gluing
   hypotheses.

In imperfect characteristic three, three descent layers must not be merged:
forms of the geometric stabilizer are classified by
\(H^1_{\mathrm{fppf}}(k,\underline{\operatorname{Aut}}(\mathcal S_1))\);
strict rational orbits in a pointed homogeneous stratum are controlled by
\(H^1_{\mathrm{fppf}}(k,S_T)\), since \(H^1(k,GL_2)=1\); and only a
nonneutral gerbe without a rational object requires banded nonabelian
\(H^2\).  A rational tensor \(T\) has neutral residual gerbe \(BS_T\), so no
\(H^2\) existence obstruction occurs there.  The radicial cube-root cover may
still need an additional square-root step to identify the stabilizer with a
fixed split model.

This is a framework, not a completed descent table.  The explicit Hopf
algebra of \(\underline{\operatorname{Aut}}(\mathcal S_1)\), all fppf
cocycles and \(H^1(k,S_T)\) sets, the occurrence of genuinely nonneutral
strata, and compatibility with DG coproduct decomposition remain Q005.

**Status: Proved and independently audited, final ACCEPT (R058). Importance
5/5; relevance 5/5.**  Frozen manifest SHA256:
`084b948071b04407135bbfaaaf4babcef7f9f7df09cb8b6a3ea86b052c8234ca`.
