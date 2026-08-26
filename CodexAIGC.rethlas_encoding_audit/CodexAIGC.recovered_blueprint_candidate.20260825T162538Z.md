# definition def:tensor-and-character-conventions

## statement

Put \(e_0=x,e_1=y\), and pair \(B=U^\vee\) with \(U\) by evaluation.  For
\(s\in U^{\otimes n}\), write

\[
Q_n(s)=\sum_{i=0}^{n-1}
1^{\otimes i}\otimes q\otimes1^{\otimes(n-1-i)}(s).
\]

For an associative, not necessarily unital, algebra \(B\), define
\(\operatorname{Char}_0(B)\) to be the set of all multiplicative linear
functionals \(B\to k\), including the zero functional.  Given
\((\chi_L,\chi_R)\in\operatorname{Char}_0(B)^2\), let

\[
C^n_{\mathrm{act}}(B;\chi_L,\chi_R)=\operatorname{Hom}_k(B^{\otimes n},k)
\]

and, over \(k=\mathbf F_2\), define

\[
\begin{aligned}
(\delta f)(b_0,\ldots,b_n)
={}&\chi_L(b_0)f(b_1,\ldots,b_n)\\
&+\sum_{i=0}^{n-1}f(b_0,\ldots,b_i b_{i+1},\ldots,b_n)\\
&+f(b_0,\ldots,b_{n-1})\chi_R(b_n).
\end{aligned}                                                    \tag{1}
\]

Its cohomology is denoted

\[
H^n_{\mathrm{act}}(B;\chi_L,\chi_R).
\]

The subscript “act” records that this is the complex actually produced by
\(d^2=0\); it prevents an implicit choice among inequivalent conventions for
nonunital Hochschild cohomology.

## proof

This is notation.  Associativity of \(B\) and multiplicativity of the two
endpoint functionals give \(\delta^2=0\): in the expansion of \(\delta^2 f\),
the two ways of multiplying three consecutive inputs agree, the two endpoint
terms agree with the adjacent endpoint/internal terms by multiplicativity,
and every resulting term occurs twice.  They therefore cancel in
\(\mathbf F_2\).  No unit is used.


# lemma lem:minimal-normal-form

## statement

Every minimal degree-\(+1\) differential on
\(A=T(U\oplus kz)\) has a unique expression

\[
d(u)=q(u),\qquad d(z)=t+az+zb                         \tag{2}
\]

with \(q:U\to U^{\otimes2}\), \(t\in U^{\otimes3}\), and \(a,b\in U\).
Moreover, \(d^2=0\) is equivalent to

\[
(q\otimes1)q=(1\otimes q)q,                           \tag{3}
\]

\[
q(a)=a\otimes a,\qquad q(b)=b\otimes b,               \tag{4}
\]

and

\[
a\otimes t+Q_3(t)+t\otimes b=0.                       \tag{5}
\]

## proof

The degree-two part of \(A\) is the direct sum

\[
A^2=U^{\otimes2}\oplus kz.
\]

Minimality says that the induced differential on indecomposables is zero, so
the \(z\)-component of \(d(u)\) vanishes for every \(u\in U\).  Thus
\(d|_U=q:U\to U^{\otimes2}\).  The degree-three part has the word-space
decomposition

\[
A^3=U^{\otimes3}\oplus Uz\oplus zU,
\]

which gives the unique \(t,a,b\) in (2).

All graded Leibniz signs are \(1\) in \(\mathbf F_2\).  Hence, for \(u\in U\),

\[
d^2(u)=\bigl((q\otimes1)+(1\otimes q)\bigr)q(u).
\]

This vanishes exactly when (3) holds.  Next expand \(d^2(z)\):

\[
\begin{aligned}
d^2(z)
={}&Q_3(t)+q(a)z+a(t+az+zb)\\
&+(t+az+zb)b+zq(b)\\
={}&\bigl(q(a)+a\otimes a\bigr)z\\
&+\bigl(a\otimes t+Q_3(t)+t\otimes b\bigr)\\
&+z\bigl(q(b)+b\otimes b\bigr).
\end{aligned}                                                    \tag{6}
\]

The two occurrences of the word \(azb\) cancel.  The three displayed lines of
(6) lie respectively in the disjoint word subspaces
\(U^{\otimes2}z\), \(U^{\otimes4}\), and \(zU^{\otimes2}\).  Thus (6)
vanishes exactly when (4) and (5) hold.  Conversely, (3)--(5) make \(d^2\)
zero on the free generators; since \(d^2\) is a degree-two derivation, it is
then zero on all of \(A\).


# lemma lem:duality-and-endpoints

## statement

Define multiplication on \(B=U^\vee\) by

\[
\langle \beta\gamma,u\rangle
=\langle\beta\otimes\gamma,q(u)\rangle.               \tag{7}
\]

Then (3) is equivalent to associativity of \(B\).  Under the identification
\(U=B^\vee\), the elements \(a,b\) define

\[
\chi_L(\beta)=\langle\beta,a\rangle,\qquad
\chi_R(\beta)=\langle\beta,b\rangle,                  \tag{8}
\]

and (4) is equivalent to
\((\chi_L,\chi_R)\in\operatorname{Char}_0(B)^2\).  If

\[
\tau(\beta_1,\beta_2,\beta_3)
=\langle\beta_1\otimes\beta_2\otimes\beta_3,t\rangle, \tag{9}
\]

then (5) is exactly \(\delta\tau=0\) in the complex (1).  In particular, \(a\)
is the left endpoint and \(b\) is the right endpoint; they are not reversed.

## proof

For \(\alpha,\beta,\gamma\in B\) and \(u\in U\),

\[
\begin{aligned}
\langle(\alpha\beta)\gamma,u\rangle
 &=\langle\alpha\otimes\beta\otimes\gamma,
       (q\otimes1)q(u)\rangle,\\
\langle\alpha(\beta\gamma),u\rangle
 &=\langle\alpha\otimes\beta\otimes\gamma,
       (1\otimes q)q(u)\rangle.
\end{aligned}
\]

The tensor pairing is nondegenerate, proving the first assertion.  Similarly,

\[
\chi_L(\beta\gamma)
=\langle\beta\otimes\gamma,q(a)\rangle,
\quad
\chi_L(\beta)\chi_L(\gamma)
=\langle\beta\otimes\gamma,a\otimes a\rangle,
\]

and the same calculation applies to \(b\).  This proves the character claim,
including the allowed case \(a=0\) or \(b=0\).

Finally evaluate the five summands of (5) on
\(\beta_0\otimes\beta_1\otimes\beta_2\otimes\beta_3\).  They give, in order,

\[
\begin{aligned}
&\chi_L(\beta_0)\tau(\beta_1,\beta_2,\beta_3),\\
&\tau(\beta_0\beta_1,\beta_2,\beta_3),\quad
 \tau(\beta_0,\beta_1\beta_2,\beta_3),\quad
 \tau(\beta_0,\beta_1,\beta_2\beta_3),\\
&\tau(\beta_0,\beta_1,\beta_2)\chi_R(\beta_3).
\end{aligned}
\]

Their sum is precisely (1) for \(n=3\).  This also audits the tensor order and
the left/right directions.


# lemma lem:unitization-repair

## statement

Let \(B^+=k1\oplus B\) be the unitization and extend the characters by

\[
\widetilde\chi_L(\lambda1+b)=\lambda+\chi_L(b),\qquad
\widetilde\chi_R(\lambda1+b)=\lambda+\chi_R(b).        \tag{10}
\]

Then the actual complex (1) is canonically the normalized Hochschild cochain
complex of the unital algebra \(B^+\) with coefficients in the unital bimodule
\({}_{\widetilde\chi_L}k_{\widetilde\chi_R}\).  Consequently

\[
H^n_{\mathrm{act}}(B;\chi_L,\chi_R)
\cong HH^n\!\left(B^+,
{}_{\widetilde\chi_L}k_{\widetilde\chi_R}\right).      \tag{11}
\]

Here the right side is ordinary unital Hochschild cohomology.  Formula (11)
does not license identifying the left side with an unspecified
\(\operatorname{Ext}_{B^e}\) convention for a nonunital ring.

## proof

The multiplication in the unitization is

\[
(\lambda1+b)(\mu1+c)=\lambda\mu1+\lambda c+\mu b+bc.
\]

Multiplicativity of \(\chi_L,\chi_R\) makes (10) unital algebra maps, hence gives
a unital \(B^+\)-bimodule.  A normalized \(n\)-cochain on \(B^+\) vanishes if
one of its inputs is \(1\).  Multilinearity therefore makes restriction to
\(B^{\otimes n}\) a vector-space isomorphism from normalized cochains to
\(\operatorname{Hom}(B^{\otimes n},k)\).  On inputs in \(B\), the unital
Hochschild differential restricts exactly to (1).

For completeness, normalization does compute ordinary unital Hochschild
cohomology.  Indeed, on the full Hochschild cosimplicial cochains define the
codegeneracies by inserting \(1\) in each possible input.  The normalized
cochains are the intersection of their kernels.  The cosimplicial identities
between these insertions and the Hochschild cofaces successively split off
the cochains containing a unit input; using the first unit input as the
contracting insertion gives a chain contraction of that complementary
degenerate summand.  Thus the full complex is the direct sum of the normalized
complex and a contractible complex, proving (11).

The warning is substantive.  Take \(B\) to be the two-dimensional zero
algebra and take both characters to be zero.  Then (1) has zero differential,
so

\[
\dim H^3_{\mathrm{act}}(B;0,0)=\dim(B^\vee)^{\otimes3}=8. \tag{12}
\]

This agrees with normalized \(HH^3(B^+,k)\).  On the other hand, if one first
unitizes the nonunital enveloping algebra \(B^e\), then
\(R=k\oplus B^e\) has a four-dimensional square-zero augmentation ideal.  The
normalized bar differential for its augmentation module is zero after
applying \(\operatorname{Hom}_R(-,k)\), so
\(\dim\operatorname{Ext}^3_R(k,k)=4^3\).  Since the zero \(B^e\)-module \(B\)
is two copies of that augmentation module,

\[
\dim\operatorname{Ext}^3_R(B,k)=2\cdot4^3=128,          \tag{13}
\]

not \(8\).  Thus “ordinary nonunital \(HH\)” must be defined before it is used.


# lemma lem:automorphisms-and-coboundaries

## statement

For fixed \(q,a,b\), replacing the degree-two generator by
\(z'=z+h\), \(h\in U^{\otimes2}\), replaces \(t\) by

\[
t'=t+a\otimes h+Q_2(h)+h\otimes b.                    \tag{14}
\]

Under \(U^{\otimes2}\cong\operatorname{Hom}(B^{\otimes2},k)\), the added
term is exactly \(\delta h\) in (1).

More generally, every degree-zero graded-algebra automorphism of \(A\) is
uniquely of the form

\[
F|_U=g\in GL(U),\qquad F(z)=z+h,                       \tag{15}
\]

and an isomorphism \(F:(A,d)\to(A,d')\) satisfies

\[
\begin{aligned}
q'&=g^{\otimes2}qg^{-1},& a'&=ga,& b'&=gb,\\
t'&=g^{\otimes3}t+(ga)\otimes h+Q^{q'}_2(h)+h\otimes(gb).
                                                               \tag{16}
\end{aligned}
\]

If \(B_q,B_{q'}\) are the dual algebras, the forward algebra isomorphism is

\[
\alpha=(g^{-1})^\vee:B_q\longrightarrow B_{q'},       \tag{17}
\]

not \(g^\vee\) in that direction.

## proof

For a fixed differential,

\[
\begin{aligned}
d(z+h)
 &=t+az+zb+Q_2(h)\\
 &=t+a(z'+h)+(z'+h)b+Q_2(h)\\
 &=\bigl(t+a\otimes h+Q_2(h)+h\otimes b\bigr)+az'+z'b,
\end{aligned}
\]

which proves (14).  Pairing its four terms with three elements of \(B\) gives
the degree-two instance of (1), so the change is exactly a coboundary.

A graded automorphism must preserve \(A^1=U\), giving \(g\in GL(U)\).  Modulo
the decomposable summand \(U^{\otimes2}\subset A^2\), it must act invertibly
on the one-dimensional degree-two indecomposable space \(kz\).  Its coefficient
on \(z\) is therefore in \(k^\times\), which is \(\{1\}\) over \(\mathbf F_2\).
This proves (15), and freeness shows that every such pair \((g,h)\) is indeed
an automorphism.

Now impose \(d'F=Fd\).  Applying this identity to \(U\) gives the first three
relations in (16).  Applying it to \(z\), then comparing the \(U^{\otimes3}\)
terms, gives the last relation.  Equation \(q'g=g^{\otimes2}q\) says that
\(g:(U,q)\to(U,q')\) is a coalgebra isomorphism.  Duality reverses arrows, so
\(g^\vee:B_{q'}\to B_q\); its inverse is exactly (17).


# proposition prop:classification

## statement

For a two-dimensional associative \(k\)-algebra \(B\), put

\[
\mathcal X(B)=
\coprod_{(\chi_L,\chi_R)\in\operatorname{Char}_0(B)^2}
H^3_{\mathrm{act}}(B;\chi_L,\chi_R).                  \tag{18}
\]

For \(\alpha\in\operatorname{Aut}(B)\), define the left action

\[
\alpha\cdot(\chi_L,\chi_R,[\tau])=
\left(
\chi_L\circ\alpha^{-1},
\chi_R\circ\alpha^{-1},
\left[\tau\circ(\alpha^{-1})^{\otimes3}\right]
\right).                                               \tag{19}
\]

The last cochain is regarded as taking values in the bimodule determined by
the first two transported characters.  Minimal DG-isomorphism classes are in
canonical bijection with

\[
\coprod_{[B]}\operatorname{Aut}(B)\backslash\mathcal X(B), \tag{20}
\]

where \([B]\) ranges over isomorphism classes of two-dimensional associative,
not necessarily unital, \(k\)-algebras.  Thus the classification formula in
the question is correct precisely when its \(HH^3\) means
\(H^3_{\mathrm{act}}\), equivalently the unitized group in (11).

## proof

The construction from a differential is given by Lemmas
`lem:minimal-normal-form` and `lem:duality-and-endpoints`.  Formula (14) shows
that a triangular generator change fixes the cohomology class.  Formulas
(16)--(17) show that a linear basis change transports the algebra, the ordered
character pair, and the cochain exactly as in (19).  Hence the construction
descends to (20).

For essential surjectivity, choose a representative \(B\) of an algebra
isomorphism class and identify \(B^\vee\) with \(U\).  Dualize its multiplication
to obtain \(q\).  A chosen ordered character pair dualizes to \(a,b\in U\), and
a representative \(\tau\) of a class in (18) dualizes to
\(t\in U^{\otimes3}\).  Associativity, character multiplicativity, and
\(\delta\tau=0\) dualize to (3), (4), and (5).  Lemma
`lem:minimal-normal-form` therefore constructs a minimal square-zero
differential realizing the chosen point.

For injectivity, first suppose \(F:(A,d)\to(A,d')\) is a DG isomorphism.
Lemma `lem:automorphisms-and-coboundaries` writes it as \((g,h)\).  The induced
algebra isomorphism is \(\alpha=(g^{-1})^\vee\); the first three formulas in
(16) give exactly the transported ordered characters, while the last says
that the transported cubic cochain differs from the target by \(\delta h\).
Thus the two points have the same orbit in (20).

Conversely, suppose two points have the same orbit in (20).  Represent the
relevant algebra isomorphism as
\(\alpha=(g^{-1})^\vee\).  Equality of the transported cohomology classes says
that, for some \(h\in U^{\otimes2}\), their cubic tensors satisfy the last
formula in (16).  The first two components of their data satisfy the other
formulas in (16).  Consequently (15) defines a DG isomorphism.  This proves
injectivity and completes the bijection.


# proposition prop:square-zero-and-ainfinity

## statement

Given \(B,\chi_L,\chi_R\), let \(E=B\oplus ke\) with

\[
bb'=bb'\text{ in }B,\qquad
be=\chi_L(b)e,\qquad eb=\chi_R(b)e,\qquad e^2=0.       \tag{21}
\]

Then \(E\) is a split three-dimensional square-zero extension of \(B\) by the
bimodule \({}_{\chi_L}k_{\chi_R}\).  It does not determine the DG class.

More precisely, place \(B\) in cohomological degree \(0\) and \(ke\) in degree
\(-1\).  Take \(m_1=0\), take \(m_2\) to be (21), and set

\[
m_3(b_1,b_2,b_3)=\tau(b_1,b_2,b_3)e                 \tag{22}
\]

with \(m_3=0\) if an input is \(e\), and \(m_n=0\) for \(n\ge4\).  Then these
operations form a minimal, generally nonunital, two-term \(A_\infty\)-algebra
of total vector-space dimension \(3\) exactly when \(\delta\tau=0\).  This is
the restricted sense in which the data form a three-dimensional
\(A_\infty\)-structure.

## proof

Associativity of (21) on three elements of \(B\) is associativity of \(B\).
The identities \((bb')e=b(b'e)\) and \(e(bb')=(eb)b'\) are respectively the
multiplicativity of \(\chi_L\) and \(\chi_R\).  The mixed identity
\((be)b'=b(eb')\) holds because both sides are
\(\chi_L(b)\chi_R(b')e\); cases with two copies of \(e\) are zero.  Thus \(E\)
is associative and \(ke\) is a square-zero ideal with quotient \(B\).

The \(A_\infty\) identity of arity \(3\) says that \(m_2\) is associative.  In
arity \(4\), evaluated on \(b_0,b_1,b_2,b_3\in B\), its five terms are exactly
the five terms of \((\delta\tau)(b_0,b_1,b_2,b_3)e\).  All signs are \(+\) over
\(\mathbf F_2\).  The arity-five terms insert the output of one \(m_3\) into
another; they vanish because that output lies in \(ke\) and \(m_3\) is zero on
an \(e\)-input.  All higher identities vanish by the same support and degree
argument.  Hence (22) gives precisely the asserted restricted structure.

The restriction matters: this is a minimal two-term structure in degrees
\(0,-1\), not the original infinite-dimensional tensor algebra \(A\), and no
strict unit is asserted.  If one asks for a strict unit, \(B\) must have a unit
on which both characters take value \(1\), and \(\tau\) must also satisfy the
usual normalization conditions.

Finally, \(E\) forgets \([\tau]\).  For the two-dimensional zero algebra
\(B\), with both characters zero, (21) is the three-dimensional zero algebra.
Nevertheless \(\delta=0\) on the actual complex, so \(t=0\) and, for example,
\(t=x\otimes x\otimes x\) give different classes.  No invertible linear change
or triangular shift can send the zero tensor to a nonzero tensor.  Thus these
are distinct DG classes with the same \(E\).


# proposition prop:finite-audit

## statement

An exhaustive computation independent of the supplied program gives:

* \(28\) based coassociative maps \(q\);
* \(8\) \(GL_2(\mathbf F_2)\)-orbits of them;
* \(1000\) based tuples \((q,a,b,t)\) satisfying (3)--(5);
* \(78\) orbits under all graded automorphisms; and
* in canonical-\(q\) order, block contributions
  \(52,5,2,4,4,5,1,5\).

These cardinalities are finite-computation results, not additional algebraic
axioms.

## proof

Here is the complete certificate boundary.  Encode a tensor in the ordered
basis \((x,y)^{\otimes n}\) as a bit vector, with \(x=0,y=1\) and the leftmost
tensor index the most significant binary digit.  Encode the coefficient of
\(e_i\otimes e_j\) in \(q(e_r)\) at bit \(4r+2i+j\).  The audit performs the
following finite loops.

1. Test all \(2^8=256\) maps \(q\) against (3).  Exactly \(28\) pass.  Acting
   by all six matrices in \(GL_2(\mathbf F_2)\) gives eight orbits.
2. For each surviving \(q\), test all four \(a\) and all four \(b\) against
   (4).  For every surviving pair, form the \(16\times8\) binary matrix of
   \(\delta:C^3\to C^4\) from (1) and enumerate its kernel.
3. Sum these kernel sizes over all based \(q,a,b\).  The result is \(1000\).
4. Act directly on every point by all \(6\cdot16=96\) pairs \((g,h)\) using
   (16).  Independently, quotient each kernel first by
   \(\operatorname{im}(\delta:C^2\to C^3)\), then by the stabilizer of \(q\).
   The two orbit computations agree block by block.

Let \(p=x^\vee,r=y^\vee\).  The deterministic representatives and all subtotal
data are:

| block | \(q\) | \([p^2,pr,rp,r^2]\) | \(q\)-orbit | \(|\operatorname{Aut}B|\) | characters \(a\) | raw / based \(q\) | raw block | DG orbits |
|---|---:|---|---:|---:|---|---:|---:|---:|
| Q0 | 0x00 | \([0,0,0,0]\) | 1 | 6 | \(0\) | 256 | 256 | 52 |
| Q1 | 0x01 | \([p,0,0,0]\) | 6 | 1 | \(0,x\) | 28 | 168 | 5 |
| Q2 | 0x08 | \([0,0,0,p]\) | 3 | 2 | \(0\) | 8 | 24 | 2 |
| Q3 | 0x21 | \([p,r,0,0]\) | 3 | 2 | \(0,x\) | 32 | 96 | 4 |
| Q4 | 0x41 | \([p,0,r,0]\) | 3 | 2 | \(0,x\) | 32 | 96 | 4 |
| Q5 | 0x61 | \([p,r,r,0]\) | 6 | 1 | \(0,x\) | 28 | 168 | 5 |
| Q6 | 0x7e | \([r,p+r,p+r,p]\) | 3 | 2 | \(0\) | 4 | 12 | 1 |
| Q7 | 0x81 | \([p,0,0,r]\) | 3 | 2 | \(0,x,y\) | 60 | 180 | 5 |

The raw-block column sums to
\(256+168+24+96+96+168+12+180=1000\).  For a more local check, the following
lists \(\dim Z^3/\dim B^3\) for every ordered character pair:

\[
\begin{array}{c|l}
Q0&(0,0):8/0\\
Q1&(0,0):3/2,(0,x):3/3,(x,0):3/3,(x,x):2/2\\
Q2&(0,0):3/2\\
Q3&(0,0):2/2,(0,x):3/3,(x,0):4/4,(x,x):2/2\\
Q4&(0,0):2/2,(0,x):4/4,(x,0):3/3,(x,x):2/2\\
Q5&(0,0):2/2,(0,x):3/3,(x,0):3/3,(x,x):3/2\\
Q6&(0,0):2/2\\
Q7&(0,0):2/2,(0,x):3/3,(0,y):3/3,
     (x,0):3/3,(x,x):2/2,(x,y):3/3,\\
   &\qquad (y,0):3/3,(y,x):3/3,(y,y):2/2.
\end{array}                                                       \tag{23}
\]

Thus the quotient-in-stages has respectively
\(52,5,2,4,4,5,1,5\) orbits.  As a third check, the histogram

\[
\begin{array}{c|rrrrrrrrrrr}
\text{number fixed}&4&16&20&24&52&256&328&336&376&384&1000\\
\text{group elements}&32&12&12&12&12&2&6&3&1&3&1
\end{array}
\]

has fixed-point sum \(7488\).  Burnside's lemma therefore gives
\(7488/96=78\), agreeing with both preceding orbit computations.

The independently written checker is
`results/CodexAIGC.dg_free_112_minimal_hochschild/CodexAIGC.independent_audit.py`
with SHA-256
`564838193E084F87EBAF1F671894BDC0D9CD56C439D89E292B1AF6D12F934634`.
Its JSON certificate contains all \(28\) based \(q\)'s, all character-pair
dimensions, all \(96\) fixed counts, and all \(78\) canonical DG representatives:
`results/CodexAIGC.dg_free_112_minimal_hochschild/CodexAIGC.independent_audit_certificate.json`,
SHA-256
`CEB6341AEE31ECA736FFA1DD0BB5200BC692AAAB63C55990CA58EC566DD13D05`.
The reproduction command and frozen input/output hashes are recorded in
`CodexAIGC.audit_manifest.json`.  The checker reads none of the supplied
classifier, finite table, or manifest.  This is the boundary at which the
structural theorem ends and exhaustive finite computation begins.


# theorem thm:minimal-weighted-dg-free-algebras-and-hochschild-data

## statement

Minimal weighted DG free algebras and Hochschild data

Work over (k=\mathbf F_2).  Let (U=kx\oplus ky), let (|x|=|y|=1),
let (|z|=2), and put (A=T(U\oplus kz)).  Differentials have cohomological
degree (+1), and DG isomorphisms are degree-zero unital graded-algebra
isomorphisms.  Restrict to the minimal stratum, meaning that the induced
differential on indecomposables is zero.

Prove, refute, or precisely repair the following theorem from the definitions.
Do not accept the supplied theoretical note or finite table as axioms; audit
their tensor directions, character conventions, Hochschild differential, and
automorphism quotient.

1. Every minimal degree-(+1) derivation has a unique expression
   \[
   d(u)=q(u),\qquad d(z)=t+az+zb,
   \]
   with (q:U\to U^{\otimes2}), (t\in U^{\otimes3}), and (a,b\in U).
   The equation (d^2=0) is equivalent to
   \[
   (q\otimes1)q=(1\otimes q)q,
   \qquad q(a)=a\otimes a,
   \qquad q(b)=b\otimes b,
   \]
   together with
   \[
   a\otimes t+
   (q\otimes1\otimes1+1\otimes q\otimes1+1\otimes1\otimes q)t+
   t\otimes b=0.
   \]

2. Let (B=U^\vee), with multiplication dual to (q).  Coassociativity of
   (q) is equivalent to associativity of (B), with no unit required.  The
   elements (a,b\in U=B^\vee) define multiplicative characters
   \(
   \chi_L,\chi_R:B\to k
   \)
   (zero characters allowed), and (t) is a Hochschild 3-cocycle with
   coefficients in the one-dimensional bimodule
   \({}_{\chi_L}k_{\chi_R}\).

3. For (h\in U^{\otimes2}), the triangular generator change
   (z\mapsto z+h) changes (t) by exactly the Hochschild coboundary
   \(\delta h\).  Linear changes of basis act by algebra isomorphisms, on the
   ordered character pair, and on the Hochschild class.  Consequently the
   minimal DG-isomorphism classes are exactly
   \[
   \coprod_{[B]}
   \operatorname{Aut}(B)\backslash
   \coprod_{(\chi_L,\chi_R)\in\operatorname{Char}(B)^2}
   HH^3(B,{}_{\chi_L}k_{\chi_R}).
   \]
   Prove both essential surjectivity and injectivity of this classification.

4. Explain the associated three-dimensional square-zero extension
   (E=B\oplus ke), its multiplication determined by the two characters, and
   why (E) alone does not remember the DG class without the Hochschild
   3-class.  State carefully in what restricted sense the data form a
   three-dimensional (A_\infty) structure.

5. Independently audit the finite consequence reported by the supplied program:
   there are (28) based coassociative (q)'s, eight (GL_2(\mathbf F_2))
   algebra types, (1000) minimal square-zero parameter points, and (78) DG
   orbits.  The eight algebra blocks contribute
   \[
   52,5,2,4,4,5,1,5.
   \]
   State which part is theorem and which part is finite computation, and give
   an auditable certificate boundary.

The final blueprint must explicitly identify any mismatch between ordinary
nonunital Hochschild cohomology, a unitized convention, and the complex actually
arising from (d^2=0).

## proof

Items 1 and 2 are proved directly in Lemmas `lem:minimal-normal-form` and
`lem:duality-and-endpoints`.  In particular, the tensor directions in the
displayed equation are correct, \(a\) is the left character, and \(b\) is the
right character.

Item 3 needs one precise repair: replace the unqualified group
\(HH^3(B,{}_{\chi_L}k_{\chi_R})\) by the explicitly defined
\(H^3_{\mathrm{act}}(B;\chi_L,\chi_R)\).  By Lemma
`lem:unitization-repair`, this is equivalently ordinary unital Hochschild
cohomology of \(B^+\) with the extended one-dimensional bimodule.  It is not,
without further definitions or hypotheses, an arbitrary nonunital
\(\operatorname{Ext}_{B^e}\) convention; equations (12)--(13) exhibit a
concrete mismatch.  Lemma `lem:automorphisms-and-coboundaries` proves the exact
coboundary formula and audits the contravariant basis-change direction.
Proposition `prop:classification` then proves both essential surjectivity and
injectivity and supplies the explicit \(\operatorname{Aut}(B)\)-action.

Item 4 is Proposition `prop:square-zero-and-ainfinity`.  The phrase
“three-dimensional \(A_\infty\) structure” is valid only for the minimal
two-term graded vector space \(B^0\oplus(ke)^{-1}\), generally without a strict
unit, with only \(m_2\) and the supported \(m_3:B^{\otimes3}\to ke\) nonzero.
The zero-algebra example there proves that \(E\) alone forgets the DG class.

Finally, Proposition `prop:finite-audit` independently confirms every number
in item 5.  The normal-form equations, the repaired cohomological
classification, and the square-zero/\(A_\infty\) interpretations are theorems.
The cardinalities \(28,8,1000,78\) and the block list are exhaustive finite
computations, certified by the independent source, full JSON representative
data, Burnside check, quotient-in-stages check, and frozen hashes stated there.
This proves the theorem in its precisely repaired form.
