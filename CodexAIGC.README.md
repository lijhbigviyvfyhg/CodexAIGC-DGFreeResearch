# DG free algebra classification workspace

This workspace records a reproducible investigation of connected free tensor DG
algebras, centered on the weighted profile `(1,1,2)` and the claims surrounding
arXiv:1805.02001v1.  The current snapshot is a research checkpoint, not the end
of the long-term project.

The strict \(k\)-rational parameter classification of profile \((1,1,2)\) is
now complete over **every field**.  The last rank-zero boundaries closed were
the six cubic-algebra families in characteristic different from three and the
Frobenius/intermediate-field table in arbitrary characteristic three
(R040/R041).
Pointwise rank-zero inertia is now also explicit in characteristics two and
three.  The group layers must be distinguished: the effective twisted group
is \(H=\operatorname{GL}_2\), the translation-rigidified linear group has an
ineffective \(\mathbb G_m\)-factor, and the full DG group additionally contains
the quadratic-translation subgroup \(\mathbb G_a^4\) in a noncentral
semidirect product.  The effective and rigidified affine/projective moduli
boundaries are now explicit, and the full DG affine and semistable stacks are
known to be neither good nor adequate.  A positive-weight relative-Theta
contraction now proves that all three rank-zero quotient stacks have
categorical quotient `Spec k` for maps to arbitrary algebraic spaces.  Hence
none has any algebraic-space coarse moduli space, and no algebraic-space map
can separate the semistable and unstable pieces.  Q005 remains open only for
the explicit imperfect-characteristic-three fppf descent calculations and
their coproduct compatibility.

## Decisive correction

For a standard all-degree-one tensor algebra `T(V)`, the restriction of the
differential is a map

\[
d|_V=\Delta:V\longrightarrow V\otimes V,
\]

and `d^2=0` is exactly coassociativity of `\Delta`.  When `V` is finite
dimensional, dualizing gives an **associative, generally noncommutative,
nonunital** algebra on `V^*`.  Commutativity requires the additional condition
that `\Delta` be cocommutative.  Thus replacing “associative” by “commutative”
without a symmetry hypothesis would be another incorrect theorem.

The two-generator counterexample

\[
d(x)=x^2,\qquad d(y)=xy
\]

is square-zero, while the dual multiplication is not commutative.  A finite
coefficient version is checked in Lean.

## Exact weighted censuses

| field | raw square-zero differentials | DG-isomorphism classes | minimal raw/classes | nonminimal raw/classes |
|---|---:|---:|---:|---:|
| `F_2` | 1,096 | 80 | 1,000 / 78 | 96 / 2 |
| `F_3` | 19,809 | 190 | 17,865 / 188 | 1,944 / 2 |
| `F_5` | 807,025 | 905 | 732,025 / 903 | 75,000 / 2 |
| `F_7` | 9,857,281 | 3,003 | 9,050,545 / 3,001 | 806,736 / 2 |

The strict-isomorphism **class count is now known over every finite field**.
If `q` is a prime power, the zero-product minimal block contributes

\[
N(q)=
\begin{cases}
q^4+q^3+4q^2+3q+6,&\operatorname{char}\mathbb F_q=2,\\
q^4+q^3+4q^2+4q+6,&\operatorname{char}\mathbb F_q=3,\\
q^4+q^3+4q^2+4q+7,&\operatorname{char}\mathbb F_q\ne2,3.
\end{cases}
\]

The seven nonzero two-dimensional algebra blocks always contribute 26
minimal classes, and the nonminimal linear-differential stratum contributes
two more.  Hence the
total is `N(q)+28`.  This gives 430, 4,922, 7,684, 16,535, and 31,521 classes
over `F_4`, `F_8`, `F_9`, `F_11`, and `F_13`, respectively.  The proof uses
the four rational conjugacy types of `GL_2(F_q)`, integral Smith forms for all
nonzero-block bar complexes, separability for the two etale blocks, and
genuine extension-field checks over `F_4/F_8/F_9`.

The finite formula is now the specialization of an arbitrary-field
structural decomposition.  Let \(\mathcal Z(k)\) be the strict orbit set of
the zero-product tensor block, and let
\(\operatorname{QExt}_2(k)\) be the set of quadratic field extensions up to
\(k\)-isomorphism, and let \(\mathcal N(k)\) be the nonzero minimal strict
orbit set.  Then \(\#\mathcal N(k)=25+\#\operatorname{QExt}_2(k)\) and

\[
\operatorname{Iso}_{(1,1,2)}(k)
\simeq
\mathcal Z(k)\ \sqcup
\mathcal N(k)
\ \sqcup\ \{\text{two nonminimal classes}\}.
\]

Equivalently,

\[
\#\operatorname{Iso}_{(1,1,2)}(k)
=\#\mathcal Z(k)+27+\#\operatorname{QExt}_2(k).
\]

This is a strict \(k\)-rational orbit statement.  It does not silently replace
nonreduced characteristic-two automorphism or character schemes by their
\(k\)-points.

The zero-product term \(\mathcal Z(k)\) is no longer an unresolved placeholder.
It is split by \(\operatorname{rank}W=2,1,0\): the rank-two quotient is affine
four-space; the rank-one tables are explicit in characteristics different from
and equal to three; and the rank-zero table is complete in every
characteristic.  Together with the nonzero and nonminimal strata, this gives
the complete arbitrary-field strict classification.

For `F_2`, the calculation starts with all `2^22=4,194,304` coefficient
vectors, imposes 53 distinct free-word coefficient slots, and quotients by
the full 96-element graded automorphism group.  Two independent enumerators,
Burnside's lemma, orbit--stabilizer checks, and a Rethlas-generated independent
auditor agree.

For every field, the nonminimal rank-one stratum has exactly two normal forms

\[
(dv,dw,dz)=(z,0,0),\qquad (z,w^2,0).
\]

For an arbitrary finite positive generator profile `m`, all candidate
differentials form an explicit finite-dimensional affine space, `d^2=0` is a
finite homogeneous quadratic free-word system, and strict DG-isomorphism is
exactly the orbit relation for the complete triangular graded automorphism
group.  This gives a terminating classification algorithm over every finite
field, although it need not produce a short classical normal-form list.

More generally, strict degree-preserving DG isomorphism between any two given
finitely generated connected positive-weight DG tensor algebras over a finite
field is decidable.  Homogeneous pieces are finite, generator images can be
enumerated, and invertibility on the indecomposable quotient gives a
weight-triangular inverse.  This statement is deliberately separate from
stable tame equivalence, quasi-isomorphism, and derived Morita equivalence.
The known 2026 undecidability reductions for general semifree DG algebras use
degree-zero generators and do not settle this positive cochain class.

The first census beyond R054's bit cutoff is now complete.  Over
\(\mathbf F_2\), profile `(2,2,2,5)` is the diagonal action

\[
(\mathbf F_2^3)^{\otimes3}/GL_3(\mathbf F_2).
\]

All `2^27` tensors give square-zero differentials.  There are exactly 801,184
strict orbits, split by essential support into 52 coproduct-decomposable and
801,132 atomic classes.  The package retains exact histograms and a stream
hash, not a queryable 801,184-row representative catalogue.

## Conceptual minimal classification

Let `U=kx+ky`, `B=U^*`, and write a minimal differential in the signed
general-field convention

\[
d(u)=q(u),\qquad d(z)=\tau+\chi_Lz-z\chi_R.
\]

Then `q^*` is an associative nonunital multiplication on `B`, `chi_L` and
`chi_R` are an ordered pair of multiplicative characters, and `tau` represents
a class in

\[
HH^3_{\mathrm{nu}}
\bigl(B,{}_{\chi_L}k_{\chi_R}\bigr).
\]

Here `C^n_nu=Hom_k(B^{\otimes n},M)` is explicitly defined.  It is the
normalized Hochschild complex of the external unitization `B^+=k+B`, hence it
computes `Ext` over `(B^+)^e`; no unspecified nonunital `B^e` convention is
being used.  Quadratic changes `z -> gamma z+h` add a coboundary and rescale the
class.  Over `F_2`, the eight two-dimensional algebra blocks contribute
`52,5,2,4,4,5,1,5`, totaling 78 minimal classes.

The associated three-dimensional ordinary algebra is only a split
square-zero extension with its graded line retained.  It forgets the cubic
class.  The accurate enhanced object is a minimal, uncurved, nonunital
`A_infinity` structure on `B[0] + ke[-1]`, with supported
`m_3:B^tensor3 -> ke`; this is not a classification of arbitrary
three-dimensional `A_infinity` algebras.

This description extends uniformly to weights `(1,1,r)`.  In the signed
convention every minimal differential is

\[
d(u)=q(u),\qquad
d(z)=\tau+a z+(-1)^{r+1}z c,
\]

and strict classes are the orbits of

\[
\left(B,\chi_L,\chi_R,
[\tau]\in HH^{r+1}_{\mathrm{nu}}
(B,{}_{\chi_L}k_{\chi_R})\right)
\]

under `Aut(B) x k^times`.  The triangular correction
`z -> gamma z+h`, `h in U^tensor r`, changes the tensor by
`tau -> gamma tau-delta h`.  For `r>=3` every differential is automatically
minimal.  Equivalently one obtains minimal, uncurved, nonunital graded
`A_infinity` objects of graded dimension `2t^0+t^(1-r)`, with only
`m_2,m_(r+1)` supported.  Degree preservation forces every isomorphism to
have only `F_1,F_r`; this is not a general three-dimensional classification.

The first new case, `F_2` with profile `(1,1,3)`, has 70,432 square-zero
differentials and 11,098 strict classes.  Its controlling class lies in
actual nonunital `HH^4`; a second literal-word implementation independently
checks the complete orbit and Burnside data.

The strict class count for `(1,1,3)` is now known over **every** finite field.
Its zero-product block is a degree-12 PORC polynomial with four branches
`q mod 6 = 2,4,1,{3,5}`; the seven nonzero algebra blocks contribute the
field-independent total 26.  Thus the totals for `q=3,4,5,7,8,9` are
899,507; 23,867,646; 317,935,295; 16,484,886,595; 79,783,489,480; and
321,706,164,095.  Direct fixed-matrix checks use genuine `F_4/F_8/F_9`
arithmetic rather than extrapolating from prime fields.

## Coproduct results

The coproduct of connected unital tensor DG algebras is the amalgamated free
product

\[
T(V)*_kT(W)\cong T(V\oplus W),
\]

with block differential, so generator profiles add.  The fixed profile
`(1,1,2)` is therefore not closed under coproduct.  In the standard degree-one
layer, finite duality and the indecomposable-ideal theorem give a free
commutative isoclass monoid, Krull--Schmidt uniqueness, and cancellation.

For the target profile itself, decomposability is now known over every field.
The zero-product block is decomposable exactly for the zero tensor and the
single nonzero pure-cube orbit \(c\,v^{\otimes3}\).  The nonzero minimal
blocks contribute
\(13+\#\operatorname{QExt}_2(k)\) decomposable classes, and both
nonminimal normal forms split.  Therefore

\[
\#\operatorname{Decomp}_{(1,1,2)}(k)
=17+\#\operatorname{QExt}_2(k),\qquad
\#\operatorname{Indecomp}_{(1,1,2)}(k)=\#\mathcal Z(k)+10.
\]

Every finite field has one quadratic extension, so exactly 18 target classes
are decomposable; over \(\mathbb F_2\), the remaining 62 are indecomposable.
This does not by itself prove general weighted cancellation.

There are now several genuine arbitrary-field weighted cancellation
theorems.  Classes admitting a pure-linear presentation form a free
commutative coproduct submonoid on sphere blocks and adjacent contractible
disk blocks.  More strongly, if a finite positive support \(S\) satisfies

\[
S\cap\Sigma_{\ge2}(S)=\varnothing,
\]

then every object supported in \(S\) has ambient Krull--Schmidt uniqueness.
The proof allows nonlinear differentials, dualizes their Taylor coordinates
to a finite colored multioperator structure, and matches indecomposable
factors by canonical projections and local centroids.  It covers every
support in \([m,2m-1]\), \(m\ge2\), including the non-linearizable example
\(dz=x^2\).

The complete fixed-\(n\) three-layer problem is now solved.  For every
field, every \(m\ge3\), and every fixed \(n\ge2\), the family supported in
\(\{m,nm-1,nm\}\) has complete invariant

\[
[(X,\ker L,q|_{\ker L})],\qquad
\operatorname{rank}L,\qquad
\dim\operatorname{coker}L,
\]

and triangular elimination splits off \(D_{nm-1}\) disk and \(S_{nm}\)
top-sphere factors.

The \(m=2\) boundary is also complete, but it requires a larger datum.  For
the fixed-\(n\) family supported in \(\{2,2n-1,2n\}\), let

\[
H_2=\ker C,\qquad
H_3=\ker L/\operatorname{im}C,\qquad
H_4=\operatorname{coker}L.
\]

Its complete invariant is

\[
\operatorname{rank}C,\qquad
\operatorname{rank}L,\qquad
[(H_2,H_3,H_4;q,a,b)],
\]

where

\[
(\operatorname{id}_{H_2}\otimes q)a
+(q\otimes\operatorname{id}_{H_2})b=0.
\]

The normal form splits off \(D_2\) and \(D_{2n-1}\) blocks and leaves the
reduced three-colored datum.  Over \(\mathbf F_2\) in scalar profile
\((1,1,1)\), this gives exactly seven strict orbits for \(n\ge3\) and eight
for \(n=2\).  Thus the mixed \(XZ/ZX\) terms that invalidate the old
two-layer normal form do not invalidate Krull--Schmidt or cancellation.

Every one of these statements is for a single fixed-\(n\), factor-closed
family.  Ambient means that factors may be sought in the whole finite
positive-weight category and are proved to return to that family.  It does
not mean that an arbitrary outside-family common factor may be cancelled, or
that different \(n\) values are mixed in one cancellation statement.
General weighted supports beyond the proved families remain open.

An isolated Session-8 Rethlas repository workflow independently SHA-bound the
frozen R048/R049 statements and proofs.  Four accepted verifier runs returned
`correct` with no critical errors or gaps; three engineering failures and one
TeX-unclean automatic run were excluded.  Here Rethlas denotes the repository
generation/verification workflow, whose configured underlying model was
`gpt-5.6-sol` at maximum reasoning effort, not a separate model named Rethlas.
Exact reduced-tensor regressions also distinguish injective image-rank strata
from full fixed-domain-dimension counts and find no atom-multiset ambiguity in
the audited windows.

The next mixed-profile test is also complete: profile `(1,2,2)` has 128
square-zero differentials and 18 DG-isomorphism classes under its full
24-element graded automorphism group.  Exactly 7 classes are coproduct
decomposable and 11 are indecomposable.  Two independent implementations find
no cancellation counterexample inside this bounded profile, which is evidence
rather than a general theorem.

Seven additional `F_2` target profiles have also been exhausted:

| profile | square-zero points | strict classes | decomposable / indecomposable |
|---|---:|---:|---:|
| `(1,3)` | 8 | 6 | 2 / 4 |
| `(2,3)` | 3 | 3 | 1 / 2 |
| `(2,2,3)` | 19 | 7 | 3 / 4 |
| `(2,3,3)` | 7 | 3 | 3 / 0 |
| `(1,3,3)` | 116 | 17 | 6 / 11 |
| `(1,2,3)` | 168 | 45 | 15 / 30 |
| `(2,3,3,3)` | 15 | 3 | 3 / 0 |

Every recursive atomic multiset in these bounded windows is unambiguous, and
57 fixed-common-factor stabilization maps give no cancellation counterexample.
These remain finite-window data.  General weighted cancellation is still open
outside the standard, linearizable, generator-separated, and all fixed
three-layer families proved above.

For the new target profile `(1,1,3)`, all proper splits are also exhausted.
Among its 11,098 classes, exactly 16 are coproduct-decomposable and 11,082
are indecomposable.  Twenty block witnesses collapse to those 16 target
classes, every recursive atomic multiset is unambiguous, and 17
fixed-common-factor stabilization maps yield no cancellation counterexample.
Again, this is a bounded profile statement only.

A larger general-support \(\mathbf F_2\) window has now been completely
classified under the full graded triangular automorphism groups.  It contains
83 nonempty profiles, 1,233,732 raw derivations, 87,647 square-zero
differentials, and 7,181 strict orbits.  Exactly 6,687 orbits are atomic and
494 decomposable; all 739 decomposition witnesses give a unique recursive
atomic multiset.  All 910 fixed-common-factor maps, comprising 1,458 source
class evaluations, are injective.  The independent implementation verifies
every orbit record, witness row, and stabilization row.  The window includes
the genuinely nonlinear change \(b\mapsto b+a^2\) in profile `(2,4,5)` and is
closed under 767 proper-subprofile checks.  It did not include `(2,2,2,5)`;
that 27-bit profile has now been exhausted separately in R055.  Its
essential-support decomposition has 52 decomposable and 801,132 atomic
orbits, with no ambiguity in the capped factor census and no collision in 59
stabilization evaluations.  Since support `{2,5}` already satisfies R045's
generator-separated hypothesis, this is a large exact classification and
regression rather than a new general cancellation theorem.  Neither
computation covers arbitrary profiles, fields, or weak equivalences, so
general weighted cancellation remains open.

## Corrected small-rank homological boundary

The target paper's Proposition 6.2 is false at `n=1`: under its hypotheses,
the full calculation for `n>=1` gives

\[
\dim H^0RHom_A(k,A)=n,\qquad
\dim H^mRHom_A(k,A)=n^{m-1}(n^2-1)\quad(m\geq1).
\]

Thus the algebra is Gorenstein for `n=1` and non-Gorenstein only for
`n>=2`; the separate zero-generator case is also Gorenstein when admitted.
The Koszul and homological-smoothness conclusions remain valid.  The
rank-one example `T_k(x), |x|=1,d=0` moreover satisfies
`RHom_{A^e}(A,A^e) ~= A` as right `A^e`-modules, so it is 0-Calabi--Yau and directly refutes Remark
6.3 in rank one.  The comparison paper arXiv:1711.01156v1 has now been read
and audited in full, including visual verification of all formula-dense pages.

## Second-Veronese correction to arXiv:1711.01156v1

For the nontrivial DG polynomial normal form `d(x_i)=x_1*x_i`, direct
Leibniz calculation gives

\[
H(A)\cong k[x_2,\ldots,x_n]^{(2)},
\]

the second Veronese subalgebra.  It is not freely polynomial on the quadratic
monomials when `n>=3`; already for `n=3`, the three proposed generators obey
`[x_2^2][x_3^2]=[x_2*x_3]^2`.  Formality survives, but the nontrivial cases
with `n>=3` are not homologically smooth.  Their Gorenstein range is exactly
`n=1`, `n=2`, or odd `n`.  This invalidates Proposition 5.1's polynomial
claim and Corollary 6.3 in rank at least three while leaving the paper's
differential/isomorphism classification intact.

## Complete infinite/nonclosed-field orbit geometry

The zero-product minimal block of profile \((1,1,2)\) is the diagonal binary
three-tensor action.  Two wedge contractions assemble into a matrix \(W_\tau\).
On the dense open stratum \(\det(W_\tau)\ne0\), the normalized tensor

\[
N_\tau=\det(W_\tau)(W_\tau^{-1})^{\otimes3}\tau
\]

is a complete invariant over every field, and the quotient is genuinely
geometric:

\[
\{\det W\ne0\}/(\operatorname{GL}_2\times\mathbb G_m)\simeq\mathbb A^4.
\]

This includes characteristics two and three.  The entire
\(\operatorname{rank}W=1\) boundary is now classified over every field:
characteristic not three uses the binary-cubic splitting, square classes, and
characteristic-two additive cosets; characteristic three uses a separate
eight-coordinate affine slice with one exceptional row direction.  Over
\(\mathbb F_{3^m}\) the rank-one orbit count is \(q(q+2)^2\).

For \(\operatorname{rank}W=0\), the strict orbit problem is now complete.  If
\(\operatorname{char}k\ne3\), the six disjoint cubic-algebra families are four
fixed algebras, \(k\times L\) for each quadratic field extension, and each
cubic field extension.  Their cardinal is

\[
4+\#\operatorname{QExt}_2(k)+\#\operatorname{FExt}_3(k).
\]

If \(\operatorname{char}k=3\), put \(K=k^3\).  The strict orbit set is four
fixed classes, the square-class family \(k^\times/(k^\times)^2\), and one copy
of \(k^2\) for every embedded degree-three intermediate field
\(K\subset L\subset k\).  The actual embedded fields, not just their abstract
isomorphism classes, index the final stratum.  Over perfect fields this last
stratum disappears and recovers \(4+|k^\times/(k^\times)^2|\).

These tables do not identify the quotient stack with a set.  The
translation-rigidified linear rank-zero action has the explicit split
factorization

\[
[X/G_0]
\simeq [X/\operatorname{GL}_2]\times B\mathbb G_m.
\]

This formula is not the full DG quotient.  Writing
\(T_2=V^{\otimes2}\simeq\mathbb G_a^4\), the full group is

\[
\widetilde G=T_2\rtimes G_0.
\]

The central kernel \(K\simeq\mathbb G_m\) of \(G_0\to H\) acts on \(T_2\)
with weight \(-1\), so the full ineffective kernel is the noncentral group
\(N=T_2\rtimes K\).  Consequently
\([X/\widetilde G]\to[X/H]\) is a relative \(BN\)-gerbe, not a product with
fixed classifying stacks, and the full stabilizer is
\(T_2\rtimes(K\times\operatorname{Stab}_H(T))\).

In characteristic two, all six cubic-algebra automorphism group schemes are
known.  For the \(k\times k[\epsilon]/(\epsilon^2)\) row, the effective
group scheme is
\(\mathcal D_2=\operatorname{Spec}k[r,s,s^{-1}]/(r^2)\): it has Krull
dimension one and reduced group \(\mathbb G_m\), but Lie dimension two, so
it is non-smooth and nonreduced.  For a separable quadratic extension \(L/k\),
\(\underline{\operatorname{Aut}}(k\times L)\) is a rank-six finite-etale
\(S_3\)-form even though its \(k\)-point group is only \(C_2\).  In
characteristic three, the square-class and nonrational branches have
finite-flat rank-six, non-smooth, nonreduced effective stabilizers with Lie
dimension one and geometric reduced part \(\mu_2\).  Thus an effective
\(k\)-point stabilizer may still be trivial while the group scheme retains
infinitesimal directions.  The remaining pointwise problem is the complete
descent-isomorphism classification on the nonrational branch; the
affine/projective moduli boundary is summarized next.

All nonzero two-dimensional associative blocks are also structurally
classified over arbitrary fields as strict \(k\)-rational orbits: the six
fixed blocks contribute 25 classes and each quadratic field extension
contributes one more.

## Rank-zero affine and projective moduli boundary

Let \(X=\Gamma^3(k^2)\) with the effective twisted \(H=\operatorname{GL}_2\)
action.  Scalar matrices act with positive weight, hence

\[
k[X]^H=k.
\]

The affine quotients by \(H\) and by the translation-rigidified \(G_0\) are
adequate in every characteristic and good exactly in characteristic zero.
The full DG affine stack and every full semistable stack are never good or
adequate because their stabilizers retain the normal unipotent subgroup
\(T_2\simeq\mathbb G_a^4\).  The scalar one-parameter subgroup extends to an
\(\mathbb A^1\)-contraction of \(X\) to zero.  Applying good-moduli
universality to the auxiliary relative-Theta family and then fppf descent
shows that, for every algebraic space \(Z\),

\[
\operatorname{Hom}(\operatorname{Spec}k,Z)
\simeq\operatorname{Hom}([X/H],Z)
\simeq\operatorname{Hom}([X/G_0],Z)
\simeq\operatorname{Hom}([X/\widetilde G],Z).
\]

Thus all three unrestricted categorical quotients are a point, while none has
an algebraic-space coarse moduli space: zero and a nonzero tensor are distinct
geometric isomorphism classes but every algebraic-space-valued map is
constant.  The relative \(BN\)-gerbe induces the same Hom sets into every
algebraic space.  Likewise, semistable and unstable pieces cannot be glued to
two distinct algebraic-space points.

After deleting the origin,

\[
[X^\times/H]\simeq[\mathbf P(X)/\operatorname{PGL}_2].
\]

The full \(\operatorname{SL}_2\)-invariant rings are \(k[\Delta]\) when the
characteristic is not two or three, \(k[J]\) in characteristic two with
\(J=AD+BC\) and \(\Delta=J^2\), and \(k[F]\) in characteristic three with
\(F=AC^3+B^3D+A^2D^2\).  Each corresponding `Proj` is one point, recording
closure equivalence rather than erasing inertia or arithmetic splitting of
strict \(k\)-orbits.  The rigidified semistable stacks are the appropriate
classifying stacks of \(S_3\) or \(\mu_3\rtimes\mu_2\), with their exact
good/adequate characteristic boundaries recorded in R053.

Over an imperfect characteristic-three field, the remaining descent problem
has three distinct layers: stabilizer forms lie in fppf `H^1(Aut(S_1))`,
strict rational orbit splitting in a homogeneous stratum is controlled by
`H^1(S_T)` because `H^1(GL_2)=1`, and only a genuinely nonneutral residual
gerbe requires banded nonabelian `H^2`.  A rational tensor has neutral
residual gerbe `B S_T`.  The explicit automorphism Hopf algebra, cocycles, all
torsor sets, and coproduct functoriality remain open.

## Artifact map

- [CodexAIGC.12_session_010_summary.zh-CN.md](CodexAIGC.12_session_010_summary.zh-CN.md)
  integrates the exact `(2,2,2,5)` census, the Lean quotient/universal
  property, the finite-field strict-isomorphism decidability boundary, and the
  unrestricted Q005 categorical/coarse theorem.
- [CodexAIGC.f2_2225_tensor_orbits/](CodexAIGC.f2_2225_tensor_orbits/)
  contains the complete 27-bit orbit census, Burnside and subgroup-lattice
  checks, essential-support factorization, and bounded stabilization data.  It
  intentionally retains no queryable 801,184-row representative table.
- [CodexAIGC.lean_tensor_quotient/](CodexAIGC.lean_tensor_quotient/)
  constructs the coefficientwise quotient tensor algebra, explicit
  noncommutative universal property, descended odd derivation, and
  generatorwise-to-global square-zero theorem in Lean 4.31 Core.
- [CodexAIGC.semifree_undecidability_boundary/](CodexAIGC.semifree_undecidability_boundary/)
  proves finite-field positive-weight strict-isomorphism decidability and
  keeps it separate from general stable-tame/quasi/Morita undecidability.  It
  includes three page-by-page paper summaries, two downloaded-unread papers,
  and an explicitly failed/unread Anick 1985 lead.
- [CodexAIGC.q005_frontier2/](CodexAIGC.q005_frontier2/)
  proves arbitrary-algebraic-space categorical universality, nonexistence of
  any coarse space, gerbe Hom descent, and the semistable/unstable gluing
  obstruction; its imperfect-characteristic-three part is an explicit
  cohomological framework, not a completed cocycle table.
- [CodexAIGC.11_session_009_summary.zh-CN.md](CodexAIGC.11_session_009_summary.zh-CN.md)
  integrates the arbitrary-ring Koszul Lean theorem, the corrected full-DG
  inertia layers, the Q005 affine/projective boundary, the isolated Rethlas
  audit, and the 83-profile cancellation window.
- [CodexAIGC.lean_koszul_arbitrary/](CodexAIGC.lean_koszul_arbitrary/)
  proves signed sparse-word Leibniz, second-Leibniz, and generatorwise-to-global
  square-zero over an arbitrary explicit commutative coefficient-ring
  interface.  Its coefficientwise equality and global square-zero theorems
  require `[DecidableEq Letter]`; for an arbitrary letter type this may be
  supplied in a `classical` section via `Classical.decEq Letter`.  R056 now
  supplies a separate quotient/universal-property package; standard Mathlib
  algebra/category comparison remains open.
- [CodexAIGC.q005_affine_moduli/](CodexAIGC.q005_affine_moduli/)
  separates effective, rigidified, and full-DG moduli, proves the affine and
  projective invariant-ring boundaries, and preserves four versioned primary
  papers with page/section notes.
- [CodexAIGC.general_cancellation_counterexample/](CodexAIGC.general_cancellation_counterexample/)
  contains the independently audited 83-profile \(\mathbf F_2\) window, full
  orbit/witness/map certificate, and the explicit `(2,3,5)` and `(2,4,5)`
  nonlinear representatives.
- [external Session-8 Rethlas audit](../CodexAIGC.RethlasSession8Audit/CodexAIGC.rethlas_session8_audit_report.zh-CN.md)
  records the four accepted SHA-bound verdicts, excluded runs, exact workflow
  versus underlying-model boundary, and reduced-tensor stress tables.
- [CodexAIGC.10_session_008_summary.zh-CN.md](CodexAIGC.10_session_008_summary.zh-CN.md)
  integrates the arbitrary-\(n\), \(m\ge3\) three-layer theorem and the
  complete \(m=2\) homology-residual boundary theorem.
- [CodexAIGC.weighted_three_layer_nm/](CodexAIGC.weighted_three_layer_nm/)
  proves the fixed-\((m,n)\), \(m\ge3\) classification, ambient
  Krull--Schmidt, and cancellation, with two exact \(\mathbf F_2\)
  regressions at \((m,n)=(3,3)\).
- [CodexAIGC.m2_three_layer_boundary/](CodexAIGC.m2_three_layer_boundary/)
  supplies the full signed equations, triangular action, homology reduction,
  colored Krull--Schmidt proof, and the seven/eight-orbit scalar tables for
  every fixed \(n\ge2\).
- [CodexAIGC.09_session_007_summary.zh-CN.md](CodexAIGC.09_session_007_summary.zh-CN.md)
  integrates the arbitrary-letter F2 Lean derivation theorem, two stronger
  weighted Krull--Schmidt frontiers, small-characteristic rank-zero inertia,
  and the Drensky--Yu cancellation source audit.
- [CodexAIGC.weighted_cancellation_frontier2/](CodexAIGC.weighted_cancellation_frontier2/)
  proves ambient factor heredity and Krull--Schmidt for generator-separated
  supports and for the full three-layer family `{m,2m-1,2m}`, with two
  independent nonlinear-triangular F2 regressions.
- [CodexAIGC.smallchar_rankzero_inertia/](CodexAIGC.smallchar_rankzero_inertia/)
  gives the ineffective-kernel stack split and the complete pointwise
  characteristic-two/three rank-zero stabilizer group schemes.
- [CodexAIGC.08_session_006_summary.zh-CN.md](CodexAIGC.08_session_006_summary.zh-CN.md)
  closes both imperfect-field rank-zero strict-orbit tables, adds the
  linearizable/separated-support cancellation theorem, and assembles the
  complete arbitrary-field strict \((1,1,2)\) classification.
- [CodexAIGC.arbitrary_char2_rankzero/](CodexAIGC.arbitrary_char2_rankzero/)
  completes the six-family rank-zero formula in characteristic different from
  three, while separating strict points from stack inertia.
- [CodexAIGC.imperfect_char3_rankzero/](CodexAIGC.imperfect_char3_rankzero/)
  completes the rank-zero strict-orbit table over every
  characteristic-three field using square classes and embedded degree-three
  intermediate fields.
- [CodexAIGC.weighted_linearizable_cancellation/](CodexAIGC.weighted_linearizable_cancellation/)
  proves free-commutative factorization and cancellation for the linearizable
  isoclass submonoid and ambient Krull--Schmidt for separated supports, with
  two independent finite regression implementations.
- [`CodexAIGC.00_scope.md`](CodexAIGC.00_scope.md) fixes conventions and scope.
- [`CodexAIGC.01_research_ledger.md`](CodexAIGC.01_research_ledger.md) is the
  importance/relevance-rated result and open-question ledger.
- [`CodexAIGC.02_classification_theorems.md`](CodexAIGC.02_classification_theorems.md)
  contains the main proofs and classification statements.
- [`CodexAIGC.03_session_001_summary.zh-CN.md`](CodexAIGC.03_session_001_summary.zh-CN.md)
  is the integrated Chinese research checkpoint.
- [`CodexAIGC.04_session_002_summary.zh-CN.md`](CodexAIGC.04_session_002_summary.zh-CN.md)
  integrates the general weighted theorem, `F_5` census, new Lean certificate,
  homological boundary correction, and further coproduct windows.
- [`CodexAIGC.05_session_003_summary.zh-CN.md`](CodexAIGC.05_session_003_summary.zh-CN.md)
  integrates the `(1,1,r)` theorem, all-finite-field class formula, `F_7` and
  `(1,1,3)` censuses, and the full 53-slot Lean certificate.
- [`CodexAIGC.06_session_004_summary.zh-CN.md`](CodexAIGC.06_session_004_summary.zh-CN.md)
  integrates the full-algebra Lean propagation, all-field `(1,1,3)` formula,
  infinite-field zero-block quotient, and second-Veronese literature correction.
- [`CodexAIGC.07_session_005_summary.zh-CN.md`](CodexAIGC.07_session_005_summary.zh-CN.md)
  integrates the full rank-one boundary, binary-cubic rank-zero reduction,
  arbitrary-field nonzero blocks, and the target-profile coproduct formula.
- [`CodexAIGC.enumeration_independent/`](CodexAIGC.enumeration_independent/)
  contains the frozen full `F_2` census, 80 representatives, stabilizers, and
  all 53 coefficient equations.
- [`CodexAIGC.minimal_classification/`](CodexAIGC.minimal_classification/)
  resolves the 78 minimal classes into `(B,chi_L,chi_R,[tau])` data.
- [`CodexAIGC.f3_minimal_classification/`](CodexAIGC.f3_minimal_classification/)
  contains the exact `F_3` classification and replayable checks.
- [`CodexAIGC.f5_minimal_classification/`](CodexAIGC.f5_minimal_classification/)
  contains the exact `F_5` classification, direct full-action closure, and
  independent Burnside/block checks.
- [`CodexAIGC.f7_minimal_classification/`](CodexAIGC.f7_minimal_classification/)
  contains the exact `F_7` classification with three independent structural,
  full-product, and Burnside checks.
- [`CodexAIGC.zero_block_burnside/`](CodexAIGC.zero_block_burnside/) proves the
  all-finite-field PORC count, the constant 26 contribution of the seven
  nonzero blocks, and the resulting total formula `N(q)+28`.
- [`CodexAIGC.profile_11r_framework/`](CodexAIGC.profile_11r_framework/)
  proves the uniform minimal `(1,1,r)`/`HH^(r+1)` classification and verifies
  its signs through `r=8`.
- [`CodexAIGC.f2_113_classification/`](CodexAIGC.f2_113_classification/)
  contains the complete `F_2`, `(1,1,3)` orbit, `HH^4`, coproduct, and bounded
  cancellation certificates from two independent implementations.
- [`CodexAIGC.all_finite_field_113/`](CodexAIGC.all_finite_field_113/)
  proves the four-branch all-finite-field `(1,1,3)` PORC formula, the universal
  nonzero-block contribution 26, and independent prime/extension-field checks.
- [`CodexAIGC.infinite_zero_block/`](CodexAIGC.infinite_zero_block/) proves the
  all-characteristic affine-four-space geometric quotient on the rank-two
  zero block and the characteristic-not-three generic rank-one atlas.
- [`CodexAIGC.infinite_zero_rank1_boundary/`](CodexAIGC.infinite_zero_rank1_boundary/)
  completes the rank-one zero-block boundary in characteristic not three,
  including square classes, Artin--Schreier cosets, stabilizers, and closures.
- [`CodexAIGC.char3_rank1_boundary/`](CodexAIGC.char3_rank1_boundary/)
  gives the characteristic-three rank-one normal forms and the
  \(q(q+2)^2\) finite-field formula.
- [`CodexAIGC.binary_cubic_boundary/`](CodexAIGC.binary_cubic_boundary/)
  treats the rank-zero divided-cubic boundary, its cubic-algebra
  correspondence, perfect-characteristic-three normal forms, the
  characteristic-two cubic-algebra reduction, versioned primary sources,
  and exact `F_3/F_9` checks.
- [`CodexAIGC.infinite_nonzero_blocks/`](CodexAIGC.infinite_nonzero_blocks/)
  classifies all nonzero minimal blocks as strict \(k\)-rational orbits and
  records their coproduct support.
- [`CodexAIGC.zero_block_coproduct_boundary/`](CodexAIGC.zero_block_coproduct_boundary/)
  proves the zero-or-pure-cube criterion; together with
  [`CodexAIGC.infinite_nonzero_blocks/`](CodexAIGC.infinite_nonzero_blocks/)
  and [`CodexAIGC.general_field_112/`](CodexAIGC.general_field_112/), it yields
  the arbitrary-field full-profile decomposability formula.
- [`CodexAIGC.dg_polynomial_veronese_audit/`](CodexAIGC.dg_polynomial_veronese_audit/)
  gives the independent cohomology matrices and the second-Veronese correction
  to arXiv:1711.01156v1 with its smoothness and Gorenstein consequences.
- [`CodexAIGC.general_field_112/`](CodexAIGC.general_field_112/) contains the
  signed arbitrary-field theorem and integer-coefficient 53-slot verifier.
- [`CodexAIGC.weighted_general_framework/`](CodexAIGC.weighted_general_framework/)
  proves the arbitrary finite-profile quadratic-locus/triangular-group orbit
  theorem and checks its size formulas against completed profiles.
- [`CodexAIGC.coproduct_structure/`](CodexAIGC.coproduct_structure/) contains
  coproduct theorems and the finite factorization census.
- [`CodexAIGC.f2_122_coproduct/`](CodexAIGC.f2_122_coproduct/) contains the
  independent `(1,2,2)` orbit, factorization, and bounded-cancellation audit.
- [`CodexAIGC.f2_next_coproduct_search/`](CodexAIGC.f2_next_coproduct_search/)
  contains seven further exact profile tables and the 57-map bounded
  cancellation search, with two independent implementations.
- [`CodexAIGC.prop62_audit/`](CodexAIGC.prop62_audit/) contains the corrected
  Proposition 6.2 boundary theorem and the explicit rank-one 0-Calabi--Yau
  bimodule/sign calculation.
- [`CodexAIGC.paper_section4_reduction/`](CodexAIGC.paper_section4_reduction/)
  reduces the paper's Section 4 tables and parameter family.
- [`CodexAIGC.lean/`](CodexAIGC.lean/) contains seven Lean 4.31 sources.  The
  two newest files construct the arbitrary-letter `F_2` sparse free-word
  derivation, prove existence, uniqueness, Leibniz and generator-to-all-word
  square-zero, and specialize it exactly to the frozen three-letter 53-slot
  implementation.  The separate R056 package now constructs an arbitrary-base
  coefficientwise quotient and explicit universal property.  Standard
  Mathlib algebra/category comparison and the 80-orbit theorem remain open.
- [`CodexAIGC.literature_work/`](CodexAIGC.literature_work/) contains the 29-page
  target-paper audit, a sixteen-record core catalog with fifteen papers read,
  PDFs, layout text, and the full 20/20-page audit of arXiv:1711.01156v1.  The
  newly read Drensky--Yu paper proves only the adjacent non-DG rank-two
  retract statement `R *_K K[z] ~= K<x,y> => R ~= K[x]`; it is not evidence
  for the weighted DG theorems.  The binary-cubic package adds a separate
  six-paper primary-source catalog, and both catalogs are imported into the
  central SQLite database.  The Ginzburg paper remains explicitly marked
  downloaded/metadata-verified rather than fully read.
  The new semifree-decidability packet adds three page-by-page reads, two
  downloaded-unread cobar papers, and one `download_failed` Anick record; no
  secondary description of Anick's theorem is promoted to verified evidence.
- [`CodexAIGC.anick1985_connected_bridge/`](CodexAIGC.anick1985_connected_bridge/)
  records the legal-access audit for Anick 1985 and isolates the effective-model,
  quasi-isomorphism-reflection, and Morita-reflection gaps.  It keeps the proposed
  connected semifree bridge open and does not claim access to the restricted full
  text.
- [`CodexAIGC.Rethlas_audit_summary.zh-CN.md`](CodexAIGC.Rethlas_audit_summary.zh-CN.md)
  records Rethlas generation/verifier runs and their exact certificate boundary.
- [`CodexAIGC.rethlas_session10_checkpoint/`](CodexAIGC.rethlas_session10_checkpoint/)
  preserves both Session-10 source-verifier outcomes: the `(2,2,2,5)` theorem was
  accepted, while the self-contained Q005 submission was rejected because two
  imported frozen computations were not included in the verifier payload.
- [`CodexAIGC.rethlas_encoding_audit/`](CodexAIGC.rethlas_encoding_audit/)
  contains deterministic rollout recovery, clean-only re-verification, and the
  encoding-provenance manifest.
- [`CodexAIGC.research.sqlite3`](CodexAIGC.research.sqlite3) is regenerated by
  [`CodexAIGC.init_database.py`](CodexAIGC.init_database.py).

## Principal replay commands

Run from PowerShell with Python 3:

```powershell
python .\CodexAIGC.minimal_classification\CodexAIGC.classify_minimal_f2_112.py
python .\CodexAIGC.f3_minimal_classification\CodexAIGC.classify_minimal_f3_112.py --check
python .\CodexAIGC.f5_minimal_classification\CodexAIGC.classify_f5_112.py --check
python .\CodexAIGC.f5_minimal_classification\CodexAIGC.verify_f5_112.py
python .\CodexAIGC.f7_minimal_classification\CodexAIGC.classify_f7_112.py --check
python .\CodexAIGC.f7_minimal_classification\CodexAIGC.verify_f7_112.py
python .\CodexAIGC.zero_block_burnside\CodexAIGC.zero_block_burnside.py --check
python .\CodexAIGC.zero_block_burnside\CodexAIGC.verify_nonzero_blocks_universal.py
python .\CodexAIGC.general_field_112\CodexAIGC.verify_general_field_112.py
python .\CodexAIGC.profile_11r_framework\CodexAIGC.verify_profile_11r_signs.py --check-only
python .\CodexAIGC.f2_113_classification\CodexAIGC.classify_f2_113.py --check-only
python .\CodexAIGC.f2_113_classification\CodexAIGC.verify_f2_113_independent.py --check-only
python .\CodexAIGC.all_finite_field_113\CodexAIGC.finite_field_113.py --check
python .\CodexAIGC.all_finite_field_113\CodexAIGC.verify_zero_block_direct.py --check
python .\CodexAIGC.all_finite_field_113\CodexAIGC.verify_nonzero_blocks_hh4.py --check
python .\CodexAIGC.infinite_zero_block\CodexAIGC.verify_infinite_zero_block.py --check-only
python .\CodexAIGC.infinite_zero_rank1_boundary\CodexAIGC.verify_rank1_boundary.py --check-only
python .\CodexAIGC.char3_rank1_boundary\CodexAIGC.verify_char3_rank1.py --check-only
python .\CodexAIGC.binary_cubic_boundary\CodexAIGC.verify_binary_cubic_boundary.py --check-only
python .\CodexAIGC.arbitrary_char2_rankzero\CodexAIGC.verify_arbitrary_char2_rankzero.py --check-only
python .\CodexAIGC.imperfect_char3_rankzero\CodexAIGC.verify_imperfect_char3_rankzero.py --check-only
python .\CodexAIGC.infinite_nonzero_blocks\CodexAIGC.verify_infinite_nonzero_blocks.py --check
python .\CodexAIGC.zero_block_coproduct_boundary\CodexAIGC.verify_zero_block_coproduct.py --check-only
python .\CodexAIGC.dg_polynomial_veronese_audit\CodexAIGC.verify_veronese_cohomology.py --check-only
python .\CodexAIGC.weighted_general_framework\CodexAIGC.verify_weighted_profile_formulas.py --check-only
python .\CodexAIGC.coproduct_structure\CodexAIGC.enumerate_f2_coproduct_factorizations.py --check-only
python .\CodexAIGC.f2_122_coproduct\CodexAIGC.enumerate_f2_122.py --check-only
python .\CodexAIGC.f2_122_coproduct\CodexAIGC.verify_f2_122_independent.py --check-only
python .\CodexAIGC.f2_next_coproduct_search\CodexAIGC.enumerate_f2_next_profiles.py --check-only
python .\CodexAIGC.f2_next_coproduct_search\CodexAIGC.verify_f2_next_profiles_independent.py --check-only
python .\CodexAIGC.weighted_linearizable_cancellation\CodexAIGC.verify_linearizable_primary.py --check-only
python .\CodexAIGC.weighted_linearizable_cancellation\CodexAIGC.verify_linearizable_independent.py --check-only
python .\CodexAIGC.weighted_cancellation_frontier2\CodexAIGC.enumerate_frontier2.py --check-only
python .\CodexAIGC.weighted_cancellation_frontier2\CodexAIGC.verify_frontier2_literal.py --check-only
python .\CodexAIGC.weighted_three_layer_nm\CodexAIGC.enumerate_three_layer_n3_f2.py --check-only
python .\CodexAIGC.weighted_three_layer_nm\CodexAIGC.verify_three_layer_n3_literal.py --check-only
python .\CodexAIGC.m2_three_layer_boundary\CodexAIGC.enumerate_m2_boundary.py --check-only
python .\CodexAIGC.m2_three_layer_boundary\CodexAIGC.verify_m2_boundary_literal.py --check-only
python .\CodexAIGC.smallchar_rankzero_inertia\CodexAIGC.verify_smallchar_rankzero_inertia.py --check-only
python .\CodexAIGC.smallchar_rankzero_inertia\CodexAIGC.verify_smallchar_rankzero_inertia_independent.py --check-only
python .\CodexAIGC.q005_affine_moduli\CodexAIGC.verify_q005_affine_moduli.py --check-only
python .\CodexAIGC.general_cancellation_counterexample\CodexAIGC.enumerate_general_cancellation.py --check-only
python .\CodexAIGC.general_cancellation_counterexample\CodexAIGC.verify_general_cancellation_independent.py --check-only
.\CodexAIGC.f2_2225_tensor_orbits\CodexAIGC.f2_2225_tensor_orbits.exe --check-only --output .\CodexAIGC.f2_2225_tensor_orbits\CodexAIGC.f2_2225_tensor_orbits_certificate.json
python -B .\CodexAIGC.f2_2225_tensor_orbits\CodexAIGC.verify_f2_2225_independent.py --check-only
& .\CodexAIGC.lean_tensor_quotient\CodexAIGC.replay.ps1
python .\CodexAIGC.lean_tensor_quotient\CodexAIGC.qa.py
python .\CodexAIGC.semifree_undecidability_boundary\CodexAIGC.verify_decidability_boundary.py --check-only
python .\CodexAIGC.q005_frontier2\CodexAIGC.verify_frontier2.py --check-only --strict
python .\CodexAIGC.prop62_audit\CodexAIGC.verify_prop62_boundary.py --max-n 4 --max-degree 5
python .\CodexAIGC.prop62_audit\CodexAIGC.verify_rank_one_cy.py --max-degree 8
python .\CodexAIGC.paper_section4_reduction\CodexAIGC.verify_section4_reduction.py
python .\CodexAIGC.init_database.py
```

Lean commands and their precise formalization boundaries are recorded in
[`CodexAIGC.lean/CodexAIGC.README.md`](CodexAIGC.lean/CodexAIGC.README.md) and
[`CodexAIGC.lean_koszul_arbitrary/CodexAIGC.README.md`](CodexAIGC.lean_koszul_arbitrary/CodexAIGC.README.md),
with the quotient/universal-property extension in
[`CodexAIGC.lean_tensor_quotient/CodexAIGC.README.md`](CodexAIGC.lean_tensor_quotient/CodexAIGC.README.md).

## Open queue

The highest-priority continuation points are:

1. complete the remaining Q005 descent boundary: compute
   `Aut(S_1)`, the imperfect-characteristic-three fppf cocycles and
   `H^1(k,S_T)` orbit splittings, determine whether genuinely nonneutral
   residual gerbes occur, and relate all of this functorially to coproduct
   decomposition; arbitrary-target categorical/coarse/gluing questions are
   closed by R058;
2. determine whether weighted coproduct cancellation or Krull--Schmidt fails
   for general supports outside the standard, linearizable,
   generator-separated, and now complete fixed-\(n\) three-layer families;
3. compare R056's explicit quotient/universal-property object with standard
   Lean `FreeAlgebra`/`TensorAlgebra` and morphism interfaces, formalize the DG
   category, ambient conjugation and coproduct object, integrate full integer
   grading, and add the finite 80-orbit certificate;
4. classify the next \((1,1,r)\) examples and relate their supported
   \(m_{r+1}\) data to broader weighted higher-algebra normal forms;
5. read the downloaded-but-unread cobar papers 1612.04801v5 and
   1910.08455v4, obtain and audit Anick 1985 from a legitimate full-text
   source, keep its current theorem description explicitly secondary until
   then, and continue isolating source-level errors in arXiv:1805.02001v1.
