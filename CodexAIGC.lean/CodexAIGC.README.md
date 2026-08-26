# Lean 4 verification ledger

## CodexAIGC.AbstractF2FreeDerivation.lean

- Result: replaces the fixed three-letter parameter family by an arbitrary
  type Letter and an arbitrary generator map
  delta : Letter → Poly Letter. The coefficient object remains F₂,
  implemented without Mathlib by Bool multiplication and XOR addition.
  Word Letter is the free noncommutative word monoid and Poly Letter is a
  finite sparse list of word terms. Semantic zero and equality are
  coefficientwise, so duplicate sparse terms cancel correctly.
- Existence and uniqueness: dWord gives the recursive extension,
  dWord_singleton verifies the generator values, and dWord_append proves
  Leibniz on arbitrary words. dWord_unique proves uniqueness among word
  operations with zero on the empty word, the same generator values, and
  Leibniz. dPoly is the F₂-linear extension; dPoly_addPoly,
  dPoly_scalePoly, and dPoly_unique prove its linearity and uniqueness.
- Polynomial Leibniz: coeff_dPoly_mulPoly proves for all finite sparse
  polynomials q,r and every output word that
  d(q*r) = d(q)*r + q*d(r) coefficientwise. Coefficientwise formulation is
  necessary because sparse lists are deliberately noncanonical.
- Square extension: coeff_d2Word_append proves the second-Leibniz identity.
  The two middle copies of d(u)*d(v) cancel by XOR. Theorems
  d2Word_zero_of_squareZeroOnGenerators and
  d2Poly_zero_of_squareZeroOnGenerators then propagate generatorwise
  square-zero to every word and every finite sparse polynomial.
- Importance: **5/5**. This is the reusable theorem that the former
  three-generator proof did not provide.
- Formalization boundary: arbitrary letter types and arbitrary finite
  generator images over F₂. This is the explicit characteristic-two
  specialization of the graded problem; it does **not** claim an
  odd-characteristic or arbitrary-ring theorem. Such a theorem needs a
  grading and Koszul signs. Infinite series and quotient algebras are also
  outside scope. In particular, this advances but does not close Q003:
  arbitrary-base coefficients, a quotient type with the tensor-algebra
  universal property, and the 80-orbit classification remain open.
- Toolchain: Lean 4.31.0, no Mathlib dependency.

Independent compile:

~~~powershell
& 'C:\Users\Administrator\.elan\bin\elan.exe' run 'leanprover/lean4:v4.31.0' lean .\CodexAIGC.AbstractF2FreeDerivation.lean
~~~

## CodexAIGC.AbstractF2FreeDerivationSpecialization.lean

- Result: an explicit specialization bridge to the frozen concrete
  (x,y,z) implementation. liftPoly converts old sparse terms to the
  abstract representation. abstract_dWord_specializes and
  abstract_dPoly_specializes prove exact computational agreement, not
  merely coefficientwise similarity.
- Final bridge: abstract_squareZeroOnGenerators_of_concrete transports the
  old three-generator hypothesis, and
  concrete_d2Poly_zero_via_abstract obtains the concrete all-polynomial
  result by invoking the arbitrary-letter theorem. Thus the existing
  53-slot certificate is a literal instance of the new abstract theorem.
- Frozen-source policy: this file imports
  CodexAIGC.GeneratorSquareZeroExtension.lean and its
  CodexAIGC.Full53CoefficientSlots.lean dependency read-only. Neither
  frozen source is modified.
- Toolchain: Lean 4.31.0, no Mathlib dependency.

Two-stage quoted-import compile from this directory:

~~~powershell
$CodexAIGCAbstractBuild = Join-Path $env:TEMP 'CodexAIGC.abstract-f2-build'
New-Item -ItemType Directory -Force -Path $CodexAIGCAbstractBuild | Out-Null

# Stage 1: produce the three imported atomic modules.
& 'C:\Users\Administrator\.elan\bin\elan.exe' run 'leanprover/lean4:v4.31.0' lean -o (Join-Path $CodexAIGCAbstractBuild 'CodexAIGC.AbstractF2FreeDerivation.olean') .\CodexAIGC.AbstractF2FreeDerivation.lean
& 'C:\Users\Administrator\.elan\bin\elan.exe' run 'leanprover/lean4:v4.31.0' lean -o (Join-Path $CodexAIGCAbstractBuild 'CodexAIGC.Full53CoefficientSlots.olean') .\CodexAIGC.Full53CoefficientSlots.lean
$env:LEAN_PATH = $CodexAIGCAbstractBuild
& 'C:\Users\Administrator\.elan\bin\elan.exe' run 'leanprover/lean4:v4.31.0' lean -o (Join-Path $CodexAIGCAbstractBuild 'CodexAIGC.GeneratorSquareZeroExtension.olean') .\CodexAIGC.GeneratorSquareZeroExtension.lean

# Stage 2: compile the independent import client.
& 'C:\Users\Administrator\.elan\bin\elan.exe' run 'leanprover/lean4:v4.31.0' lean .\CodexAIGC.AbstractF2FreeDerivationSpecialization.lean
~~~

## `CodexAIGC.GeneratorSquareZeroExtension.lean`

- Result: upgrades the finite generator-square certificate to the full free
  F₂ tensor algebra represented by the existing sparse word polynomials.
  It reuses `Word`, `Poly`, `dWord`, `dPoly`, `polyZero`, and
  `SquareZeroOnGenerators` from the frozen
  `CodexAIGC.Full53CoefficientSlots.lean`; that source is not modified.
- Second-Leibniz certificate: `coeff_d2Word_append` proves, at every output
  word, the coefficient identity
  `d²(u ++ v) = d²(u) * v + u * d²(v)`.  The proof applies the recursive
  Leibniz rule twice and explicitly cancels the two identical
  `d(u) * d(v)` contributions by Bool XOR, i.e. characteristic two.  It
  does not assume this identity or any all-word square-zero conclusion.
- Global extension: `d2Word_zero_of_squareZeroOnGenerators` inducts over
  arbitrary-length words, and
  `d2Poly_zero_of_squareZeroOnGenerators` then inducts over arbitrary finite
  sparse polynomials.  The latter remains coefficientwise correct when a
  sparse list contains duplicate words, because the proof uses `polyZero`
  and proves that injective prefix/suffix reindexing preserves XOR
  cancellation.  Corollaries connect both the 53 computed slots and the 53
  displayed formulas directly to square-zero on every polynomial.
- Reuse/build note: direct source import is inconvenient only because the
  frozen filename contains literal dots rather than a module directory.
  The new file imports it as the quoted atomic module
  `«CodexAIGC.Full53CoefficientSlots»`; therefore the dependency is first
  compiled to an `.olean` in a temporary search path.  No duplicate copy or
  adapter source is needed.
- Importance: **5/5**. It closes the logical gap between checking `d²` on
  generators and claiming that the recursively extended derivation is a
  differential on the whole free algebra.
- Relevance to the `(1,1,2)` project: **5/5**. It turns the existing 53-slot
  generator certificate into an unbounded-word and arbitrary finite-
  polynomial certificate for the exact parameterized differential used by
  the project.
- Formalization coverage: the concrete free associative F₂ tensor algebra
  on `x,y,z`, arbitrary word length, arbitrary finite sparse polynomial,
  and the existing parameter family.  It does **not** cover odd
  characteristic/Koszul signs, infinite formal series, quotient algebras,
  arbitrary coefficient rings, or an abstract tensor-algebra universal
  property.
- Toolchain: Lean `4.31.0`, no Mathlib dependency.

Compile with this exact two-stage PowerShell command from this directory:

```powershell
$CodexAIGCLeanBuild = Join-Path $env:TEMP 'CodexAIGC.lean-build'
New-Item -ItemType Directory -Force -Path $CodexAIGCLeanBuild | Out-Null
& 'C:\Users\Administrator\.elan\bin\elan.exe' run 'leanprover/lean4:v4.31.0' lean -o (Join-Path $CodexAIGCLeanBuild 'CodexAIGC.Full53CoefficientSlots.olean') .\CodexAIGC.Full53CoefficientSlots.lean
$env:LEAN_PATH = $CodexAIGCLeanBuild
& 'C:\Users\Administrator\.elan\bin\elan.exe' run 'leanprover/lean4:v4.31.0' lean .\CodexAIGC.GeneratorSquareZeroExtension.lean
```

## `CodexAIGC.Full53CoefficientSlots.lean`

- Result: formalizes the complete 53 free-word coefficient slots for the
  most general degree-one differential on
  `F₂<x,y,z>` with weights `(1,1,2)`.  The file defines the 22 input
  coefficients, a sparse noncommutative word polynomial representation,
  letter differentials, recursive characteristic-two graded-Leibniz word
  differentiation, and its linear extension to polynomials.  It then
  computes `d²(x)`, `d²(y)`, and `d²(z)` through that evaluator and proves
  that their coefficients are exactly the indexed formulas in
  `CodexAIGC.coefficient_equations.md`, including both corrected plus signs
  in the displayed formula for `dz` and the five-summand pure-quartic
  formula for `d²(z)`.
- Finite-coordinate certificate: the degree-three basis has 12 pairwise
  distinct words and the degree-four basis has 29 pairwise distinct words.
  The slot list has `24+29=53` entries and is duplicate-free.  Separate
  support theorems prove that every sparse term actually produced by the
  three generator squares lies in the appropriate 12/29-word list.  Hence
  semantic coefficientwise vanishing on every word is equivalent to all 53
  enumerated coefficients being zero; a second theorem replaces those
  computed coefficients by the displayed closed formulas.
- Importance: **5/5**. It closes the full coefficient-expansion gap behind
  the exhaustive F₂ enumeration and prevents a formula table from being
  accepted merely because it was duplicated in the prover.
- Relevance to the `(1,1,2)` project: **5/5**. It certifies all
  `2·dim A³ + dim A⁴ = 24+29=53` square-zero coordinates used by the
  independent census.
- Formalization coverage: exact sparse free-word differentiation through
  weights three and four and square-zero on the three free generators.  It
  does **not** package the unbounded tensor algebra as an abstract graded
  algebra, prove the universal derivation-extension theorem over arbitrary
  rings, or formalize the category of DG-algebra morphisms.
- Toolchain: Lean `4.31.0`, no Mathlib dependency.

Compile with:

```powershell
& 'C:\Users\Administrator\.elan\bin\elan.exe' run 'leanprover/lean4:v4.31.0' lean .\CodexAIGC.Full53CoefficientSlots.lean
```

## `CodexAIGC.RankOneNormalization.lean`

- Result: every nonzero linear functional `ell : F₂² → F₂` admits an
  adapted ordered basis `(v,w)` with `ell(v)=1` and `ell(w)=0`.  For an
  arbitrary quadratic part `q`, the file defines the degree-two coordinate
  change induced by `z' = z+q(v)`, proves that it is an involution (hence
  invertible), and verifies in the new coordinates that `d(v)=z'` while
  `d(w)` has no `z'` component.  An abstract square-zero lemma also records
  `d(z')=d²(v)=0`.
- Stabilizer certificate: the kernel of a nonzero functional on `F₂²` has a
  unique nonzero vector.  Consequently every injective linear change
  preserving `ell` fixes the kernel generator `w`; this certifies the
  residual-basis fact used to keep the surviving `w²` coefficient invariant.
- Importance: **5/5**. It formalizes the normalization step previously
  assumed by the rank-one coefficient certificate.
- Relevance to the `(1,1,2)` project: **5/5**. It covers the formerly missing
  adapted-basis and `z`-translation part of the route to
  `CodexAIGC.RankOneNormalForms.lean`; the two files jointly certify all
  substantive finite coefficient gates, but are not packaged as one formal
  tensor-algebra isomorphism theorem.
- Formalization coverage: exact finite-coordinate proof over `F₂`, with no
  Mathlib dependency.  It does **not** formalize tensor products,
  derivation extension, the induced change of all quadratic tensor-basis
  coordinates, or arbitrary-field normalization.
- Toolchain: Lean `4.31.0`, no Mathlib dependency.

Compile with:

```powershell
& 'C:\Users\Administrator\.elan\bin\elan.exe' run 'leanprover/lean4:v4.31.0' lean .\CodexAIGC.RankOneNormalization.lean
```

## `CodexAIGC.StandardDualCounterexample.lean`

- Result: the coefficient map `Δ(x)=x⊗x`, `Δ(y)=x⊗y` is coassociative; its
  two-dimensional finite dual is associative, distributive over the F₂ vector
  addition, and noncommutative because `e_x e_y=e_y` while `e_y e_x=0`.
- Importance: **5/5**. It corrects the ambient algebraic category used by the
  standard-graded classification.
- Relevance to the `(1,1,2)` project: **5/5**. The same coassociative/associative
  duality is the base of the minimal weighted classification.
- Formalization coverage: finite coefficient certificate for the explicit
  counterexample. It does **not** yet formalize tensor-algebra derivations or
  the general classification equivalence.
- Toolchain: Lean `4.31.0`, no Mathlib dependency.

Compile with:

```powershell
& 'C:\Users\Administrator\.elan\bin\elan.exe' run 'leanprover/lean4:v4.31.0' lean .\CodexAIGC.StandardDualCounterexample.lean
```

## `CodexAIGC.RankOneNormalForms.lean`

- Result: in the already-normalized rank-one case
  `d(v)=z`, `d(z)=0`,
  `d(w)=A vv+B vw+C wv+D ww`, the coefficients of the four distinct
  `z`-containing free words in `d²(w)` are `A,A,B,C`. Their vanishing forces
  `A=B=C=0`, leaving exactly the two normal forms `D=0,1`. The file also
  expands all eight possible cubic coefficients and verifies that both
  surviving forms have `d²(w)=0` coefficientwise.
- Cohomology certificate: for the finite degree-one-to-degree-two complex,
  the `D=0` closed vectors are exactly `{0,w}`, whereas the `D=1` closed
  vectors are exactly `{0}`. Since a connected DG algebra has no degree-one
  boundaries, these are its degree-one cohomology representatives. The Lean
  file also proves that no injective map can send every closed vector in the
  first complex to a closed vector in the second, so a chain isomorphism is
  impossible.
- Importance: **5/5**. It certifies the complete nonminimal/rank-one branch
  after normalization and distinguishes its two surviving classes by a
  cohomological invariant.
- Relevance to the `(1,1,2)` project: **5/5**. These are precisely the two
  nonminimal orbits found independently in the exhaustive F₂ census.
- Formalization coverage: finite coefficient expansion for all twelve
  possible free words in `d²(w)` (four containing `z`, eight cubic in
  `v,w`) and an exhaustive check of the four degree-one vectors. It
  **assumes** the rank-one normalization, does not formalize the full tensor
  algebra or all graded automorphisms, and does not claim a full
  DG-isomorphism classification theorem.
- Toolchain: Lean `4.31.0`, no Mathlib dependency.

Compile with:

```powershell
& 'C:\Users\Administrator\.elan\bin\elan.exe' run 'leanprover/lean4:v4.31.0' lean .\CodexAIGC.RankOneNormalForms.lean
```
