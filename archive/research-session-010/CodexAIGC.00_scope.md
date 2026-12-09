# Connected nonstandard-graded DG free algebras: research scope

## Primary research question

For a field (k) and a fixed positively graded generator space (V), classify
degree-(+1), square-zero graded derivations on the tensor algebra (T(V)), up
to degree-zero DG-algebra isomorphism, beginning with

\[
k=\mathbf F_2,\qquad V=\mathbf F_2x\oplus\mathbf F_2y\oplus\mathbf F_2z,
\qquad |x|=|y|=1,\quad |z|=2.
\]

The longer-term target is a finite algebraic datum extending the
finite-dimensional associative nonunital algebra that controls the
standard-graded tensor-algebra case, together with a functorial description of
DG coproducts.  Commutative algebras describe only the extra cocommutative
subclass.

## Conventions fixed for the first computation

- Cohomological grading: (d:A^n\to A^{n+1}).
- Algebra: the unital free associative algebra (A=T(V)), with (A^0=k).
- Connected does **not** mean minimal.  Thus the degree-one differentials may
  contain the degree-two generator (z).
- A DG isomorphism is a unital degree-zero graded algebra isomorphism commuting
  with (d).
- Over \(\mathbf F_2\), the graded Leibniz sign becomes numerically invisible,
  but implementations retain the degree-aware formula as a documented
  convention.
- The initial enumeration is a classification for the fixed weighted generator
  multiset ((1,1,2)), not a claim about arbitrary presentations of the same
  underlying graded algebra.

## Scope boundaries

### In scope now

1. Exact finite enumeration over \(\mathbf F_2\).
2. The complete triangular graded automorphism group, including
   (z\mapsto z+q(x,y)).
3. Minimal and nonminimal strata, orbit sizes, stabilizers, and low-degree
   cohomological invariants.
4. A literature map covering weighted DG tensor algebras, finite-dimensional
   associative/nonunital algebras (including the commutative subclass), low-dimensional associative algebras, and
   coproduct/free-product structures.
5. Rethlas verification and selective Lean 4 formalization.

### Out of scope for the first enumeration

- Quasi-isomorphism or derived-Morita classification.
- Changing the generator degree multiset.
- Fields other than \(\mathbf F_2\), except when formulating the general
  structural framework.
- A claim that the computed orbit list already supplies the final conceptual
  classification.

## FINER assessment

| Criterion | Score | Reason |
|---|---:|---|
| Feasible | 5/5 | The raw parameter space has only (2^{22}) points and the graded automorphism group is finite. |
| Interesting | 5/5 | Weighted generators introduce linear indecomposable differentials and nonlinear triangular coordinate changes absent from the standard case. |
| Novel | 4/5 | The exact orbit census and a coproduct-compatible replacement datum appear nonstandard; novelty remains subject to literature audit. |
| Ethical | 5/5 | Pure mathematics and local computation; no human-subject or privacy issues. |
| Relevant | 5/5 | Directly tests the proposed extension of the corrected standard-graded classification. |
| **Average** | **4.8/5** | |

## Subquestions

1. What are the exact \(\operatorname{Aut}_{\mathrm{gr.alg}}T(V)\)-orbits of
   square-zero degree-(+1) derivations for ((1,1,2)) over \(\mathbf F_2\)?
2. Which finite algebraic structure captures these orbits conceptually, and
   how does it reduce to an associative nonunital algebra in the standard case?
3. What operation on the classification datum represents the DG-algebra
   coproduct/free product?

## Evidence policy

The user's warning about Mao--Xie--Yang--Abla is treated as authoritative for
the research direction, but the proposed word "commutative" is not adopted:
direct calculation gives associative, generally noncommutative finite duals.
Source attribution, the precise theorem statement, and every claim about
errors in arXiv:1805.02001v1 will be independently audited.
Computational conclusions are accepted only after an independent implementation
and orbit-accounting checks agree.
