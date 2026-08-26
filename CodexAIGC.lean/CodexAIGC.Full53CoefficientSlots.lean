/-!
Finite Lean 4 certificate for all 53 free-word coefficient slots of a
degree-one derivation on the weighted tensor algebra

  F₂<x,y,z>,  |x|=|y|=1, |z|=2.

The certificate has two deliberately separate layers.

* `dWord` is a recursive noncommutative word differentiator implementing
  the graded Leibniz rule.  Since the coefficient field is F₂, every
  Koszul sign evaluates to `+1`.  `dPoly` extends it linearly to sparse
  F₂-polynomials; repeated terms cancel through the coefficient evaluator
  `coeff`.
* `formulaU` and `formulaZ` are the indexed closed formulas for the 24 and
  29 coefficients.  The comparison theorems derive these tables from
  `dPoly (dGenerator ...)`; they are not definitions of the differentiator.

The final finite-coordinate theorem states that square-zero on the three
free generators is equivalent to vanishing of the explicit, duplicate-free
list of 53 slots.  It uses no Mathlib and no unproved declarations.

Coverage boundary: this file formalizes the sparse free-word calculation
through weights three and four, including the Leibniz extension needed for
`d²` on generators.  It does not package the unbounded tensor algebra as an
abstract graded algebra, prove the universal extension theorem for arbitrary
coefficient rings, or formalize the category of DG-algebra morphisms.
-/

namespace CodexAIGC.Full53CoefficientSlots

/-! ## Coefficients and noncommutative words -/

/-- The two degree-one generators. -/
inductive U where
  | x
  | y
deriving DecidableEq, Repr

/-- All generators, with `z` of weight two. -/
inductive Letter where
  | x
  | y
  | z
deriving DecidableEq, Repr

open U Letter

abbrev Word := List Letter

def letterOf : U → Letter
  | .x => .x
  | .y => .y

def letterWeight : Letter → Nat
  | .x => 1
  | .y => 1
  | .z => 2

def wordWeight : Word → Nat
  | [] => 0
  | a :: w => letterWeight a + wordWeight w

/-- The 22 independent coefficients of the most general degree-one map. -/
structure Parameters where
  ell : U → Bool
  c : U → U → U → Bool
  t : U → U → U → Bool
  alpha : U → Bool
  beta : U → Bool

/-- A sparse term.  Zero-coefficient terms are retained so that the word
support is independent of parameter values. -/
structure Term where
  scalar : Bool
  word : Word
deriving DecidableEq, Repr

abbrev Poly := List Term

def singleton (a : Bool) (w : Word) : Poly := [⟨a, w⟩]

def addPoly (p q : Poly) : Poly := p ++ q

def scalePoly (a : Bool) (p : Poly) : Poly :=
  p.map fun term => ⟨a && term.scalar, term.word⟩

def mulPoly (p q : Poly) : Poly :=
  p.flatMap fun left =>
    q.map fun right =>
      ⟨left.scalar && right.scalar, left.word ++ right.word⟩

/-- XOR coefficient of a word.  Thus duplicate sparse terms cancel over F₂. -/
def coeff : Poly → Word → Bool
  | [], _ => false
  | term :: rest, w =>
      Bool.xor (term.scalar && decide (term.word = w)) (coeff rest w)

def polyZero (p : Poly) : Prop :=
  ∀ w : Word, coeff p w = false

/-! ## The general differential and its independent Leibniz extension -/

def du (p : Parameters) (i : U) : Poly :=
  [ ⟨p.c i .x .x, [.x, .x]⟩,
    ⟨p.c i .x .y, [.x, .y]⟩,
    ⟨p.c i .y .x, [.y, .x]⟩,
    ⟨p.c i .y .y, [.y, .y]⟩,
    ⟨p.ell i, [.z]⟩ ]

def dz (p : Parameters) : Poly :=
  [ ⟨p.t .x .x .x, [.x, .x, .x]⟩,
    ⟨p.t .x .x .y, [.x, .x, .y]⟩,
    ⟨p.t .x .y .x, [.x, .y, .x]⟩,
    ⟨p.t .x .y .y, [.x, .y, .y]⟩,
    ⟨p.t .y .x .x, [.y, .x, .x]⟩,
    ⟨p.t .y .x .y, [.y, .x, .y]⟩,
    ⟨p.t .y .y .x, [.y, .y, .x]⟩,
    ⟨p.t .y .y .y, [.y, .y, .y]⟩,
    ⟨p.alpha .x, [.x, .z]⟩,
    ⟨p.alpha .y, [.y, .z]⟩,
    ⟨p.beta .x, [.z, .x]⟩,
    ⟨p.beta .y, [.z, .y]⟩ ]

def dLetter (p : Parameters) : Letter → Poly
  | .x => du p .x
  | .y => du p .y
  | .z => dz p

/-- Recursive graded-Leibniz differentiation of one word.  In F₂ the sign
`(-1)^|head|` is `+1`, so both summands are appended with XOR semantics. -/
def dWord (p : Parameters) : Word → Poly
  | [] => []
  | a :: rest =>
      addPoly
        (mulPoly (dLetter p a) (singleton true rest))
        (mulPoly (singleton true [a]) (dWord p rest))

/-- F₂-linear extension of `dWord` to sparse polynomials. -/
def dPoly (p : Parameters) (q : Poly) : Poly :=
  q.flatMap fun term => scalePoly term.scalar (dWord p term.word)

def dGenerator (p : Parameters) : Letter → Poly
  | .x => du p .x
  | .y => du p .y
  | .z => dz p

def d2Generator (p : Parameters) (a : Letter) : Poly :=
  dPoly p (dGenerator p a)

/-! Coefficient lemmas let later proofs reduce linearity before expanding
individual word derivatives.  This keeps the 188 sparse contributions to
`d²(z)` kernel-checkable without a monolithic normalization step. -/

theorem coeff_addPoly (p q : Poly) (w : Word) :
    coeff (addPoly p q) w = Bool.xor (coeff p w) (coeff q w) := by
  unfold addPoly
  induction p with
  | nil => simp [coeff]
  | cons term rest ih =>
      simp [coeff, ih]

theorem coeff_scalePoly (a : Bool) (p : Poly) (w : Word) :
    coeff (scalePoly a p) w = (a && coeff p w) := by
  induction p with
  | nil => simp [scalePoly, coeff]
  | cons term rest ih =>
      change
        Bool.xor
          ((a && term.scalar) && decide (term.word = w))
          (coeff (scalePoly a rest) w) =
        (a && Bool.xor
          (term.scalar && decide (term.word = w))
          (coeff rest w))
      rw [ih, Bool.and_xor_distrib_left]
      simp [Bool.and_assoc]

def linearDerivativeCoeff (p : Parameters) : Poly → Word → Bool
  | [], _ => false
  | term :: rest, w =>
      Bool.xor
        (term.scalar && coeff (dWord p term.word) w)
        (linearDerivativeCoeff p rest w)

theorem coeff_dPoly (p : Parameters) (q : Poly) (w : Word) :
    coeff (dPoly p q) w = linearDerivativeCoeff p q w := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        coeff
          (addPoly (scalePoly term.scalar (dWord p term.word))
            (dPoly p rest)) w =
        Bool.xor
          (term.scalar && coeff (dWord p term.word) w)
          (linearDerivativeCoeff p rest w)
      rw [coeff_addPoly, coeff_scalePoly, ih]

/-! ## The degree-three and degree-four free-word bases -/

inductive Basis3 where
  | xxx | xxy | xyx | xyy | yxx | yxy | yyx | yyy
  | xz | yz | zx | zy
deriving DecidableEq, Repr

def basis3Word : Basis3 → Word
  | .xxx => [.x, .x, .x]
  | .xxy => [.x, .x, .y]
  | .xyx => [.x, .y, .x]
  | .xyy => [.x, .y, .y]
  | .yxx => [.y, .x, .x]
  | .yxy => [.y, .x, .y]
  | .yyx => [.y, .y, .x]
  | .yyy => [.y, .y, .y]
  | .xz => [.x, .z]
  | .yz => [.y, .z]
  | .zx => [.z, .x]
  | .zy => [.z, .y]

def allBasis3 : List Basis3 :=
  [.xxx, .xxy, .xyx, .xyy, .yxx, .yxy, .yyx, .yyy,
   .xz, .yz, .zx, .zy]

inductive Basis4 where
  | xxxx | xxxy | xxyx | xxyy | xyxx | xyxy | xyyx | xyyy
  | yxxx | yxxy | yxyx | yxyy | yyxx | yyxy | yyyx | yyyy
  | xxz | xyz | xzx | xzy | yxz | yyz | yzx | yzy
  | zxx | zxy | zyx | zyy | zz
deriving DecidableEq, Repr

def basis4Word : Basis4 → Word
  | .xxxx => [.x, .x, .x, .x]
  | .xxxy => [.x, .x, .x, .y]
  | .xxyx => [.x, .x, .y, .x]
  | .xxyy => [.x, .x, .y, .y]
  | .xyxx => [.x, .y, .x, .x]
  | .xyxy => [.x, .y, .x, .y]
  | .xyyx => [.x, .y, .y, .x]
  | .xyyy => [.x, .y, .y, .y]
  | .yxxx => [.y, .x, .x, .x]
  | .yxxy => [.y, .x, .x, .y]
  | .yxyx => [.y, .x, .y, .x]
  | .yxyy => [.y, .x, .y, .y]
  | .yyxx => [.y, .y, .x, .x]
  | .yyxy => [.y, .y, .x, .y]
  | .yyyx => [.y, .y, .y, .x]
  | .yyyy => [.y, .y, .y, .y]
  | .xxz => [.x, .x, .z]
  | .xyz => [.x, .y, .z]
  | .xzx => [.x, .z, .x]
  | .xzy => [.x, .z, .y]
  | .yxz => [.y, .x, .z]
  | .yyz => [.y, .y, .z]
  | .yzx => [.y, .z, .x]
  | .yzy => [.y, .z, .y]
  | .zxx => [.z, .x, .x]
  | .zxy => [.z, .x, .y]
  | .zyx => [.z, .y, .x]
  | .zyy => [.z, .y, .y]
  | .zz => [.z, .z]

def allBasis4 : List Basis4 :=
  [.xxxx, .xxxy, .xxyx, .xxyy, .xyxx, .xyxy, .xyyx, .xyyy,
   .yxxx, .yxxy, .yxyx, .yxyy, .yyxx, .yyxy, .yyyx, .yyyy,
   .xxz, .xyz, .xzx, .xzy, .yxz, .yyz, .yzx, .yzy,
   .zxx, .zxy, .zyx, .zyy, .zz]

theorem basis3_count : allBasis3.length = 12 := by decide
theorem basis4_count : allBasis4.length = 29 := by decide

theorem basis3_words_have_weight_three (b : Basis3) :
    wordWeight (basis3Word b) = 3 := by
  cases b <;> decide

theorem basis4_words_have_weight_four (b : Basis4) :
    wordWeight (basis4Word b) = 4 := by
  cases b <;> decide

/-- The twelve displayed degree-three free words are pairwise distinct. -/
theorem basis3_words_nodup :
    (allBasis3.map basis3Word).Nodup := by decide

/-- The twenty-nine displayed degree-four free words are pairwise distinct. -/
theorem basis4_words_nodup :
    (allBasis4.map basis4Word).Nodup := by decide

/-! ## The explicit 24 + 29 slot enumeration -/

inductive Slot where
  | atU (source : U) (basis : Basis3)
  | atZ (basis : Basis4)
deriving DecidableEq, Repr

def uSlots : List Slot :=
  (allBasis3.map (Slot.atU .x)) ++
  (allBasis3.map (Slot.atU .y))

def zSlots : List Slot := allBasis4.map Slot.atZ

def allSlots : List Slot := uSlots ++ zSlots

theorem u_slot_count : uSlots.length = 24 := by decide
theorem z_slot_count : zSlots.length = 29 := by decide
theorem twenty_four_plus_twenty_nine : 24 + 29 = 53 := by decide
theorem all_slot_count : allSlots.length = 53 := by decide

/-- No coordinate slot is repeated (the source generator is part of a
degree-three slot). -/
theorem all_slots_nodup : allSlots.Nodup := by decide

/-! ## Closed coefficient formulas, kept separate from the differentiator -/

def sumU (f : U → Bool) : Bool :=
  Bool.xor (f .x) (f .y)

def xor3 (a b c : Bool) : Bool :=
  Bool.xor a (Bool.xor b c)

def xor5 (a b c d e : Bool) : Bool :=
  Bool.xor a (Bool.xor b (Bool.xor c (Bool.xor d e)))

def formulaUPure (p : Parameters) (i a b c : U) : Bool :=
  xor3
    (p.ell i && p.t a b c)
    (sumU fun q => p.c i q c && p.c q a b)
    (sumU fun q => p.c i a q && p.c q b c)

def formulaURightZ (p : Parameters) (i a : U) : Bool :=
  Bool.xor
    (p.ell i && p.alpha a)
    (sumU fun q => p.c i a q && p.ell q)

def formulaULeftZ (p : Parameters) (i a : U) : Bool :=
  Bool.xor
    (p.ell i && p.beta a)
    (sumU fun q => p.c i q a && p.ell q)

def formulaU (p : Parameters) (i : U) : Basis3 → Bool
  | .xxx => formulaUPure p i .x .x .x
  | .xxy => formulaUPure p i .x .x .y
  | .xyx => formulaUPure p i .x .y .x
  | .xyy => formulaUPure p i .x .y .y
  | .yxx => formulaUPure p i .y .x .x
  | .yxy => formulaUPure p i .y .x .y
  | .yyx => formulaUPure p i .y .y .x
  | .yyy => formulaUPure p i .y .y .y
  | .xz => formulaURightZ p i .x
  | .yz => formulaURightZ p i .y
  | .zx => formulaULeftZ p i .x
  | .zy => formulaULeftZ p i .y

def formulaZPure (p : Parameters) (a b c d : U) : Bool :=
  xor5
    (sumU fun i => p.c i a b && p.t i c d)
    (sumU fun j => p.c j b c && p.t a j d)
    (sumU fun k => p.c k c d && p.t a b k)
    (p.alpha a && p.t b c d)
    (p.beta d && p.t a b c)

def formulaZLeftZ (p : Parameters) (a b : U) : Bool :=
  xor3
    (sumU fun i => p.ell i && p.t i a b)
    (sumU fun i => p.beta i && p.c i a b)
    (p.beta a && p.beta b)

def formulaZMiddleZ (p : Parameters) (a b : U) : Bool :=
  sumU fun i => p.ell i && p.t a i b

def formulaZRightZ (p : Parameters) (a b : U) : Bool :=
  xor3
    (sumU fun i => p.ell i && p.t a b i)
    (sumU fun i => p.alpha i && p.c i a b)
    (p.alpha a && p.alpha b)

def formulaZZ (p : Parameters) : Bool :=
  sumU fun i => p.ell i && Bool.xor (p.alpha i) (p.beta i)

def formulaZ (p : Parameters) : Basis4 → Bool
  | .xxxx => formulaZPure p .x .x .x .x
  | .xxxy => formulaZPure p .x .x .x .y
  | .xxyx => formulaZPure p .x .x .y .x
  | .xxyy => formulaZPure p .x .x .y .y
  | .xyxx => formulaZPure p .x .y .x .x
  | .xyxy => formulaZPure p .x .y .x .y
  | .xyyx => formulaZPure p .x .y .y .x
  | .xyyy => formulaZPure p .x .y .y .y
  | .yxxx => formulaZPure p .y .x .x .x
  | .yxxy => formulaZPure p .y .x .x .y
  | .yxyx => formulaZPure p .y .x .y .x
  | .yxyy => formulaZPure p .y .x .y .y
  | .yyxx => formulaZPure p .y .y .x .x
  | .yyxy => formulaZPure p .y .y .x .y
  | .yyyx => formulaZPure p .y .y .y .x
  | .yyyy => formulaZPure p .y .y .y .y
  | .xxz => formulaZRightZ p .x .x
  | .xyz => formulaZRightZ p .x .y
  | .xzx => formulaZMiddleZ p .x .x
  | .xzy => formulaZMiddleZ p .x .y
  | .yxz => formulaZRightZ p .y .x
  | .yyz => formulaZRightZ p .y .y
  | .yzx => formulaZMiddleZ p .y .x
  | .yzy => formulaZMiddleZ p .y .y
  | .zxx => formulaZLeftZ p .x .x
  | .zxy => formulaZLeftZ p .x .y
  | .zyx => formulaZLeftZ p .y .x
  | .zyy => formulaZLeftZ p .y .y
  | .zz => formulaZZ p

def derivedUCoeff (p : Parameters) (i : U) (b : Basis3) : Bool :=
  coeff (d2Generator p (letterOf i)) (basis3Word b)

def derivedZCoeff (p : Parameters) (b : Basis4) : Bool :=
  coeff (d2Generator p .z) (basis4Word b)

def slotCoeff (p : Parameters) : Slot → Bool
  | .atU i b => derivedUCoeff p i b
  | .atZ b => derivedZCoeff p b

def formulaSlot (p : Parameters) : Slot → Bool
  | .atU i b => formulaU p i b
  | .atZ b => formulaZ p b

/-- The coefficient table for `d²(u_i)` is obtained by executing the sparse
word-level Leibniz differentiator. -/
theorem derived_u_coefficients_are_formulas
    (p : Parameters) (i : U) (b : Basis3) :
    derivedUCoeff p i b = formulaU p i b := by
  cases i <;> cases b <;>
    simp [derivedUCoeff, d2Generator, dGenerator, letterOf, dPoly, dWord, dLetter,
      du, dz, addPoly, mulPoly, singleton, scalePoly, coeff, basis3Word,
      formulaU, formulaUPure, formulaURightZ, formulaULeftZ, sumU, xor3,
      Bool.xor_comm, Bool.xor_left_comm,
      Bool.and_comm]

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- The coefficient table for `d²(z)` is obtained by executing the same
word-level Leibniz differentiator. -/
theorem derived_z_coefficients_are_formulas
    (p : Parameters) (b : Basis4) :
    derivedZCoeff p b = formulaZ p b := by
  cases b <;>
    simp [derivedZCoeff, d2Generator, dGenerator, coeff_dPoly,
      linearDerivativeCoeff, dWord, dLetter, du, dz, addPoly, mulPoly,
      singleton, coeff, basis4Word, formulaZ, formulaZPure,
      formulaZLeftZ, formulaZMiddleZ, formulaZRightZ, formulaZZ,
      sumU, xor3, xor5, Bool.and_xor_distrib_left,
      Bool.and_xor_distrib_right, Bool.xor_comm,
      Bool.xor_left_comm, Bool.and_comm]

set_option maxHeartbeats 200000
set_option maxRecDepth 1000

theorem every_slot_is_the_displayed_formula
    (p : Parameters) (slot : Slot) :
    slotCoeff p slot = formulaSlot p slot := by
  cases slot with
  | atU i b => exact derived_u_coefficients_are_formulas p i b
  | atZ b => exact derived_z_coefficients_are_formulas p b

/-! ## Exhaustive support and the finite-coordinate square-zero theorem -/

def Supported (basis : List Word) (q : Poly) : Prop :=
  ∀ term : Term, term ∈ q → term.word ∈ basis

theorem coeff_false_outside_support (basis : List Word) (q : Poly)
    (hSupported : Supported basis q) (w : Word) (hNotMem : w ∉ basis) :
    coeff q w = false := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      have hTermMem : term.word ∈ basis :=
        hSupported term (by simp)
      have hTermNe : term.word ≠ w := by
        intro hEq
        apply hNotMem
        simpa [hEq] using hTermMem
      have hRestSupported : Supported basis rest := by
        intro other hOther
        exact hSupported other (by simp [hOther])
      simp [coeff, hTermNe, ih hRestSupported]

theorem polyZero_iff_basis_coefficients (basis : List Word) (q : Poly)
    (hSupported : Supported basis q) :
    polyZero q ↔ ∀ w : Word, w ∈ basis → coeff q w = false := by
  constructor
  · intro hZero w _
    exact hZero w
  · intro hCoordinates w
    by_cases hMem : w ∈ basis
    · exact hCoordinates w hMem
    · exact coeff_false_outside_support basis q hSupported w hMem

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- Every sparse term produced in `d²(x)` or `d²(y)` is one of the twelve
degree-three basis words.  This is checked from the differentiator, not
assumed from the formula table. -/
theorem d2_u_supported (p : Parameters) (i : U) :
    Supported (allBasis3.map basis3Word)
      (d2Generator p (letterOf i)) := by
  cases i <;>
    simp [Supported, d2Generator, dGenerator, letterOf, dPoly, dWord,
      dLetter, du, dz, addPoly, mulPoly, singleton, scalePoly,
      allBasis3, basis3Word]

/-- Every sparse term produced in `d²(z)` is one of the twenty-nine
degree-four basis words. -/
theorem d2_z_supported (p : Parameters) :
    Supported (allBasis4.map basis4Word) (d2Generator p .z) := by
  simp [Supported, d2Generator, dGenerator, dPoly, dWord, dLetter,
    du, dz, addPoly, mulPoly, singleton, scalePoly,
    allBasis4, basis4Word]

set_option maxHeartbeats 200000
set_option maxRecDepth 1000

def UCoordinatesZero (p : Parameters) (i : U) : Prop :=
  ∀ b : Basis3, derivedUCoeff p i b = false

def ZCoordinatesZero (p : Parameters) : Prop :=
  ∀ b : Basis4, derivedZCoeff p b = false

theorem polyZero_d2_u_iff_coordinates (p : Parameters) (i : U) :
    polyZero (d2Generator p (letterOf i)) ↔ UCoordinatesZero p i := by
  rw [polyZero_iff_basis_coefficients
    (allBasis3.map basis3Word) (d2Generator p (letterOf i))
    (d2_u_supported p i)]
  constructor
  · intro h b
    exact h (basis3Word b) (by
      apply List.mem_map.mpr
      exact ⟨b, by cases b <;> decide, rfl⟩)
  · intro h w hMem
    rcases List.mem_map.mp hMem with ⟨b, _, hb⟩
    subst w
    exact h b

theorem polyZero_d2_z_iff_coordinates (p : Parameters) :
    polyZero (d2Generator p .z) ↔ ZCoordinatesZero p := by
  rw [polyZero_iff_basis_coefficients
    (allBasis4.map basis4Word) (d2Generator p .z)
    (d2_z_supported p)]
  constructor
  · intro h b
    exact h (basis4Word b) (by
      apply List.mem_map.mpr
      exact ⟨b, by cases b <;> decide, rfl⟩)
  · intro h w hMem
    rcases List.mem_map.mp hMem with ⟨b, _, hb⟩
    subst w
    exact h b

/-- Semantic square-zero on the three free generators: each sparse
polynomial `d(d(generator))` has zero coefficient at every word. -/
def SquareZeroOnGenerators (p : Parameters) : Prop :=
  polyZero (d2Generator p .x) ∧
  polyZero (d2Generator p .y) ∧
  polyZero (d2Generator p .z)

/-- Vanishing of the concrete duplicate-free list of 53 coordinates. -/
def All53SlotsZero (p : Parameters) : Prop :=
  ∀ slot : Slot, slot ∈ allSlots → slotCoeff p slot = false

theorem all_53_slots_zero_iff_coordinates (p : Parameters) :
    All53SlotsZero p ↔
      UCoordinatesZero p .x ∧
      UCoordinatesZero p .y ∧
      ZCoordinatesZero p := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro b
      exact h (.atU .x b) (by
        simp [allSlots, uSlots, zSlots, allBasis3]
        cases b <;> decide)
    · intro b
      exact h (.atU .y b) (by
        simp [allSlots, uSlots, zSlots, allBasis3]
        cases b <;> decide)
    · intro b
      exact h (.atZ b) (by
        simp [allSlots, uSlots, zSlots, allBasis4]
        cases b <;> decide)
  · rintro ⟨hx, hy, hz⟩ slot _
    cases slot with
    | atU source b =>
        cases source
        · exact hx b
        · exact hy b
    | atZ b => exact hz b

/-- Main finite-coordinate theorem: the literal Leibniz-derived `d²`
vanishes on all three generators iff all 53 enumerated slots vanish. -/
theorem squareZeroOnGenerators_iff_all_53_slots_zero (p : Parameters) :
    SquareZeroOnGenerators p ↔ All53SlotsZero p := by
  rw [all_53_slots_zero_iff_coordinates]
  have hx : polyZero (d2Generator p .x) ↔ UCoordinatesZero p .x := by
    simpa [letterOf] using polyZero_d2_u_iff_coordinates p U.x
  have hy : polyZero (d2Generator p .y) ↔ UCoordinatesZero p .y := by
    simpa [letterOf] using polyZero_d2_u_iff_coordinates p U.y
  simp only [SquareZeroOnGenerators]
  rw [hx, hy, polyZero_d2_z_iff_coordinates]

/-- The same theorem stated using the displayed closed formulas.  Its proof
passes through `every_slot_is_the_displayed_formula`, which was derived from
`dWord`/`dPoly`. -/
theorem squareZeroOnGenerators_iff_all_53_formulas_zero (p : Parameters) :
    SquareZeroOnGenerators p ↔
      ∀ slot : Slot, slot ∈ allSlots → formulaSlot p slot = false := by
  rw [squareZeroOnGenerators_iff_all_53_slots_zero]
  constructor
  · intro h slot hMem
    rw [← every_slot_is_the_displayed_formula]
    exact h slot hMem
  · intro h slot hMem
    rw [every_slot_is_the_displayed_formula]
    exact h slot hMem

end CodexAIGC.Full53CoefficientSlots
