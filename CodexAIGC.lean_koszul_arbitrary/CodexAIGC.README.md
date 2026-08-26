# Arbitrary-ring Koszul sparse derivation certificate

## Frozen theorem surface

`CodexAIGC.KoszulSparseDerivation.lean` is a self-contained Lean 4.31
formalization of the following finite free-word result.

- `Letter` is arbitrary and carries a parity map `Letter → Bool`.
  `natParity` supplies the bridge from any natural grading
  `degree : Letter → Nat` by reduction modulo two.
- Coefficients range over an arbitrary `CoeffRing R`.  This local class
  explicitly lists the commutative-ring identities used in the proof.
  The class fields are hypotheses passed to every theorem, not global Lean
  `axiom` declarations.  Some standard derived identities (`zero_mul`,
  `neg_mul`, etc.) are redundantly included as fields to keep this
  Mathlib-free interface small and auditable.
- `Poly R Letter` is a finite sparse list of coefficient/word terms.
  Duplicate words are interpreted by coefficient summation; equality and
  zero are therefore stated coefficientwise rather than as raw list
  equality.
- `dWord` is the recursive odd Koszul extension of an arbitrary generator
  map `delta`; `dWord_append` proves the signed word Leibniz rule.
- `twistPoly` applies `(-1)^|word|` term by term.
  `coeff_dPoly_mulPoly` proves the full signed Leibniz rule for arbitrary
  finite, possibly inhomogeneous sparse polynomials.
- `OddGeneratorMap parity delta` explicitly requires every word occurring
  in `delta a` to have parity `parity(a)+1`.  Under this necessary
  hypothesis, `dWord_homogeneous` propagates odd homogeneity.
- `coeff_d2Word_append` proves

  ```text
  d²(uv) = d²(u)v + u d²(v)
  ```

  coefficientwise.  Its two middle coefficients are
  `(-1)^(|u|+1)` and `(-1)^|u|`; `signed_cross_zero` cancels them by the
  additive-inverse law over an arbitrary characteristic.
- `d2Word_zero_of_squareZeroOnGenerators` and
  `d2Poly_zero_of_squareZeroOnGenerators` propagate generatorwise
  square-zero to every word and every finite sparse polynomial.

Importance: **5/5**. Relevance to Q003: **5/5**. This removes the former
F₂-only boundary for the derivation-extension and square-zero theorem.

## Honest boundary

This package proves a theorem about the explicit finite sparse-word model.
It does **not** construct a quotient type identifying coefficientwise-equal
sparse lists, prove the tensor algebra's categorical universal property,
formalize DG-algebra morphisms/categories, handle infinite formal series,
or formalize the `(1,1,2)` 80-orbit classification. `CoeffRing` is a
self-contained sufficient axiom interface, not an instance of Mathlib's
ring hierarchy (Mathlib is not imported). Integer gradings are covered only
through their parity data; the checked bridge included here is from natural
degrees via `natParity`.

## Lean 4.31 two-stage replay

From this directory:

```powershell
$CodexAIGCKoszulBuild = Join-Path $env:TEMP 'CodexAIGC.koszul-build'
New-Item -ItemType Directory -Force -Path $CodexAIGCKoszulBuild | Out-Null

# Stage 1: compile the atomic theorem module.
& 'C:\Users\Administrator\.elan\bin\elan.exe' run 'leanprover/lean4:v4.31.0' lean `
  -o (Join-Path $CodexAIGCKoszulBuild 'CodexAIGC.KoszulSparseDerivation.olean') `
  .\CodexAIGC.KoszulSparseDerivation.lean

# Stage 2: compile a separate quoted-import client and print dependencies.
$env:LEAN_PATH = $CodexAIGCKoszulBuild
& 'C:\Users\Administrator\.elan\bin\elan.exe' run 'leanprover/lean4:v4.31.0' lean `
  .\CodexAIGC.KoszulSparseDerivationAudit.lean
```

The audit client uses `#print axioms` on the key results.  Lean 4.31 reports
the standard kernel dependencies `[propext, Quot.sound]` for the Leibniz and
second-Leibniz statements, and additionally `Classical.choice` for the final
all-polynomial theorem (the support/reindexing proof splits on existence of
a preimage word).  There is no project-defined `axiom`; the coefficient-ring
laws and odd-homogeneity facts are explicit theorem parameters.  Thus the
certificate is not advertised as constructive or axiom-free in the strict
Lean kernel sense.
