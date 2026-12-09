/-!
Finite Lean 4 certificate for the normalized rank-one branch of the
`(1,1,2)` DG-free-algebra calculation over F₂.

This file deliberately works at coefficient level.  It assumes that a
rank-one linear part has already been normalized to

  d(v) = z,   d(z) = 0,
  d(w) = A vv + B vw + C wv + D ww.

In characteristic two the graded Leibniz signs disappear.  The coefficients
of the four distinct degree-four words containing `z` in `d²(w)` are

  zv : A,   vz : A,   zw : B,   wz : C.

The certificate proves that their simultaneous vanishing forces
`A = B = C = 0`, leaving exactly the two choices `D = 0,1`.  It then checks
the degree-one-to-degree-two complex for these two normal forms: because
there are no degree-one boundaries in a connected DG algebra, the two
degree-one cohomology spaces have respectively the closed vectors `{0,w}`
and `{0}`.  The final theorem rules out even an injective map preserving
closed vectors, hence in particular rules out a chain isomorphism between
these two finite complexes.

This is not a formalization of the normalization step, the whole tensor
algebra, or the full DG-isomorphism classification.
-/

namespace CodexAIGC.RankOneNormalForms

/-- The four quadratic words in the degree-one letters `v,w`. -/
inductive QuadWord where
  | vv
  | vw
  | wv
  | ww
deriving DecidableEq, Repr

/-- The four degree-four words containing the degree-two letter `z` that
occur when differentiating a quadratic word in `v,w`. -/
inductive ZWord where
  | zv
  | vz
  | zw
  | wz
deriving DecidableEq, Repr

/-- The eight cubic words in `v,w` that can occur in the part of `d²(w)`
not containing `z`. -/
inductive CubicWord where
  | vvv
  | vvw
  | vwv
  | vww
  | wvv
  | wvw
  | wwv
  | www
deriving DecidableEq, Repr

/-- Coefficients `(A,B,C,D)` of
`d(w) = A vv + B vw + C wv + D ww` over F₂. -/
structure Parameters where
  A : Bool
  B : Bool
  C : Bool
  D : Bool
deriving DecidableEq, Repr

/-- Coefficient of a quadratic word in `d(w)`. -/
def dwCoeff (p : Parameters) : QuadWord → Bool
  | .vv => p.A
  | .vw => p.B
  | .wv => p.C
  | .ww => p.D

/-- Coefficient table for the `z`-containing part of the differential of a
quadratic word.  Over F₂ the Leibniz rule gives

`d(vv)=zv+vz`, `d(vw)=zw+(terms without z)`,
`d(wv)=wz+(terms without z)`, and `d(ww)` has no `z`-term. -/
def dQuadZCoeff : QuadWord → ZWord → Bool
  | .vv, .zv => true
  | .vv, .vz => true
  | .vw, .zw => true
  | .wv, .wz => true
  | _, _ => false

/-- XOR-sum of the four possible quadratic contributions to a coefficient
of the `z`-containing part of `d²(w)=d(d(w))`. -/
def d2ZCoeff (p : Parameters) (word : ZWord) : Bool :=
  Bool.xor
    (dwCoeff p .vv && dQuadZCoeff .vv word)
    (Bool.xor
      (dwCoeff p .vw && dQuadZCoeff .vw word)
      (Bool.xor
        (dwCoeff p .wv && dQuadZCoeff .wv word)
        (dwCoeff p .ww && dQuadZCoeff .ww word)))

/-- Coefficients of the cubic, `z`-free part obtained by differentiating
one quadratic word.  For example, the cubic part of `d(vw)` is `v·d(w)`,
and that of `d(ww)` is `d(w)·w + w·d(w)`.  The `www` coefficient in
the latter is `D xor D = 0`. -/
def dQuadCubicCoeff (p : Parameters) : QuadWord → CubicWord → Bool
  | .vv, _ => false
  | .vw, .vvv => p.A
  | .vw, .vvw => p.B
  | .vw, .vwv => p.C
  | .vw, .vww => p.D
  | .vw, _ => false
  | .wv, .vvv => p.A
  | .wv, .vwv => p.B
  | .wv, .wvv => p.C
  | .wv, .wwv => p.D
  | .wv, _ => false
  | .ww, .vvw => p.A
  | .ww, .vww => p.B
  | .ww, .wvv => p.A
  | .ww, .wvw => Bool.xor p.C p.B
  | .ww, .wwv => p.C
  | .ww, .www => Bool.xor p.D p.D
  | .ww, _ => false

/-- Cubic coefficient in `d²(w)`, obtained by weighting the differential
of each quadratic word by its coefficient in `d(w)`. -/
def d2CubicCoeff (p : Parameters) (word : CubicWord) : Bool :=
  Bool.xor
    (dwCoeff p .vv && dQuadCubicCoeff p .vv word)
    (Bool.xor
      (dwCoeff p .vw && dQuadCubicCoeff p .vw word)
      (Bool.xor
        (dwCoeff p .wv && dQuadCubicCoeff p .wv word)
        (dwCoeff p .ww && dQuadCubicCoeff p .ww word)))

theorem d2ZCoeff_zv (p : Parameters) : d2ZCoeff p .zv = p.A := by
  rcases p with ⟨A, B, C, D⟩
  cases A <;> cases B <;> cases C <;> cases D <;> rfl

theorem d2ZCoeff_vz (p : Parameters) : d2ZCoeff p .vz = p.A := by
  rcases p with ⟨A, B, C, D⟩
  cases A <;> cases B <;> cases C <;> cases D <;> rfl

theorem d2ZCoeff_zw (p : Parameters) : d2ZCoeff p .zw = p.B := by
  rcases p with ⟨A, B, C, D⟩
  cases A <;> cases B <;> cases C <;> cases D <;> rfl

theorem d2ZCoeff_wz (p : Parameters) : d2ZCoeff p .wz = p.C := by
  rcases p with ⟨A, B, C, D⟩
  cases A <;> cases B <;> cases C <;> cases D <;> rfl

/-- All four coefficients of `d²(w)` involving `z` vanish. -/
def ZPartVanishes (p : Parameters) : Prop :=
  ∀ word : ZWord, d2ZCoeff p word = false

def CubicPartVanishes (p : Parameters) : Prop :=
  ∀ word : CubicWord, d2CubicCoeff p word = false

/-- Finite coefficient-level version of `d²(w)=0`: every possible free
word coefficient, split into the `z`-containing and cubic parts, vanishes. -/
def SquareZeroAtW (p : Parameters) : Prop :=
  ZPartVanishes p ∧ CubicPartVanishes p

/-- The four distinct free-word coefficients force `A=B=C=0`.
The repeated coefficient `A` is checked on both `zv` and `vz`. -/
theorem zPart_vanishes_iff (p : Parameters) :
    ZPartVanishes p ↔ p.A = false ∧ p.B = false ∧ p.C = false := by
  constructor
  · intro h
    have hzv := h ZWord.zv
    have hvz := h ZWord.vz
    have hzw := h ZWord.zw
    have hwz := h ZWord.wz
    rw [d2ZCoeff_zv] at hzv
    rw [d2ZCoeff_vz] at hvz
    rw [d2ZCoeff_zw] at hzw
    rw [d2ZCoeff_wz] at hwz
    exact ⟨hzv, hzw, hwz⟩
  · rintro ⟨hA, hB, hC⟩ word
    cases word
    · rw [d2ZCoeff_zv]
      exact hA
    · rw [d2ZCoeff_vz]
      exact hA
    · rw [d2ZCoeff_zw]
      exact hB
    · rw [d2ZCoeff_wz]
      exact hC

def normal0 : Parameters := ⟨false, false, false, false⟩
def normal1 : Parameters := ⟨false, false, false, true⟩

/-- After the `z`-coefficient equations, the only remaining parameter is
`D ∈ F₂`, giving exactly the two displayed normal forms. -/
theorem only_two_normal_forms (p : Parameters) (h : ZPartVanishes p) :
    p = normal0 ∨ p = normal1 := by
  have hABC := (zPart_vanishes_iff p).mp h
  rcases p with ⟨A, B, C, D⟩
  rcases hABC with ⟨hA, hB, hC⟩
  cases hA
  cases hB
  cases hC
  cases D
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem normal0_zPartVanishes : ZPartVanishes normal0 := by
  exact (zPart_vanishes_iff normal0).mpr ⟨rfl, rfl, rfl⟩

theorem normal1_zPartVanishes : ZPartVanishes normal1 := by
  exact (zPart_vanishes_iff normal1).mpr ⟨rfl, rfl, rfl⟩

theorem normal0_ne_normal1 : normal0 ≠ normal1 := by decide

theorem normal0_cubicPartVanishes : CubicPartVanishes normal0 := by
  intro word
  cases word <;> rfl

theorem normal1_cubicPartVanishes : CubicPartVanishes normal1 := by
  intro word
  cases word <;> rfl

theorem normal0_squareZeroAtW : SquareZeroAtW normal0 :=
  ⟨normal0_zPartVanishes, normal0_cubicPartVanishes⟩

theorem normal1_squareZeroAtW : SquareZeroAtW normal1 :=
  ⟨normal1_zPartVanishes, normal1_cubicPartVanishes⟩

/-- Complete finite coefficient classification in the normalized rank-one
ansatz: `d²(w)=0` holds exactly for `D=0` or `D=1` with `A=B=C=0`. -/
theorem squareZeroAtW_iff_normal_forms (p : Parameters) :
    SquareZeroAtW p ↔ p = normal0 ∨ p = normal1 := by
  constructor
  · intro h
    exact only_two_normal_forms p h.1
  · rintro (rfl | rfl)
    · exact normal0_squareZeroAtW
    · exact normal1_squareZeroAtW

/-- Coefficients of a degree-one vector `vCoord·v + wCoord·w`. -/
structure DegOneVec where
  vCoord : Bool
  wCoord : Bool
deriving DecidableEq, Repr

/-- Coordinates on the degree-two basis `(vv,vw,wv,ww,z)`. -/
structure DegTwoVec where
  vvCoord : Bool
  vwCoord : Bool
  wvCoord : Bool
  wwCoord : Bool
  zCoord : Bool
deriving DecidableEq, Repr

def zeroOne : DegOneVec := ⟨false, false⟩
def vOne : DegOneVec := ⟨true, false⟩
def wOne : DegOneVec := ⟨false, true⟩
def vPlusW : DegOneVec := ⟨true, true⟩

def zeroTwo : DegTwoVec := ⟨false, false, false, false, false⟩

/-- Degree-one differential for the normal form indexed by `epsilon`:
`d(v)=z` and `d(w)=epsilon·ww`. -/
def dOne (epsilon : Bool) (p : DegOneVec) : DegTwoVec :=
  ⟨false, false, false, p.wCoord && epsilon, p.vCoord⟩

def Closed (epsilon : Bool) (p : DegOneVec) : Prop :=
  dOne epsilon p = zeroTwo

/-- For `D=0`, the closed degree-one vectors are exactly `{0,w}`. -/
theorem closed_normal0_iff (p : DegOneVec) :
    Closed false p ↔ p = zeroOne ∨ p = wOne := by
  rcases p with ⟨v, w⟩
  cases v <;> cases w <;>
    simp [Closed, dOne, zeroTwo, zeroOne, wOne]

/-- For `D=1`, the only closed degree-one vector is `0`. -/
theorem closed_normal1_iff (p : DegOneVec) :
    Closed true p ↔ p = zeroOne := by
  rcases p with ⟨v, w⟩
  cases v <;> cases w <;>
    simp [Closed, dOne, zeroTwo, zeroOne]

theorem zeroOne_closed_normal0 : Closed false zeroOne := by rfl
theorem wOne_closed_normal0 : Closed false wOne := by rfl
theorem zeroOne_closed_normal1 : Closed true zeroOne := by rfl
theorem wOne_not_closed_normal1 : ¬ Closed true wOne := by
  simp [Closed, dOne, wOne, zeroTwo]
theorem zeroOne_ne_wOne : zeroOne ≠ wOne := by decide

/-- The closed-vector spaces have different finite sizes.  More strongly,
there is no injective map from degree one to degree one that sends every
closed vector of the `D=0` complex to a closed vector of the `D=1` complex.
Any chain isomorphism would induce such a map, so the two finite complexes
(and hence the two normalized DG algebras) cannot be isomorphic.

This theorem formalizes only this necessary finite-complex obstruction; it
does not define the ambient category of DG-algebra morphisms. -/
theorem no_closed_injective_map :
    ¬ ∃ f : DegOneVec → DegOneVec,
      (∀ p q, f p = f q → p = q) ∧
      (∀ p, Closed false p → Closed true (f p)) := by
  rintro ⟨f, hinjective, hclosed⟩
  have hfzeroClosed : Closed true (f zeroOne) :=
    hclosed zeroOne zeroOne_closed_normal0
  have hfwClosed : Closed true (f wOne) :=
    hclosed wOne wOne_closed_normal0
  have hfzero : f zeroOne = zeroOne :=
    (closed_normal1_iff (f zeroOne)).mp hfzeroClosed
  have hfw : f wOne = zeroOne :=
    (closed_normal1_iff (f wOne)).mp hfwClosed
  have heq : zeroOne = wOne :=
    hinjective zeroOne wOne (hfzero.trans hfw.symm)
  exact zeroOne_ne_wOne heq

end CodexAIGC.RankOneNormalForms
