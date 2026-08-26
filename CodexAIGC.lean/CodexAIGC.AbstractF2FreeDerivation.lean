/-!
An abstract, Mathlib-free derivation-square theorem for free
noncommutative F₂ word polynomials.

Letter is arbitrary. A finite sparse polynomial is a list of pairs
(coefficient, word); duplicate words are interpreted by XOR through coeff.
Given only a generator map delta : Letter -> Poly Letter, dWord delta is
its recursive Leibniz extension to words and dPoly delta is its F₂-linear
extension to finite sparse polynomials.

The central argument proves coefficientwise that

  d²(uv) = d²(u)v + u d²(v).

The two middle copies of d(u)d(v) cancel by Bool XOR. Consequently,
square-zero on every generator implies square-zero on every word and every
finite sparse polynomial.

Coverage boundary: this is the characteristic-two specialization, so no
Koszul sign or grading datum is needed. It does not assert the corresponding
odd-characteristic theorem, where a grading and Koszul signs must be tracked.
-/

namespace CodexAIGC.AbstractF2FreeDerivation

abbrev Word (Letter : Type) := List Letter

structure Term (Letter : Type) where
  scalar : Bool
  word : Word Letter
deriving DecidableEq, Repr

abbrev Poly (Letter : Type) := List (Term Letter)

def singleton {Letter : Type} (a : Bool) (w : Word Letter) : Poly Letter :=
  [⟨a, w⟩]

def addPoly {Letter : Type} (p q : Poly Letter) : Poly Letter :=
  p ++ q

def scalePoly {Letter : Type} (a : Bool) (p : Poly Letter) : Poly Letter :=
  p.map fun term => ⟨a && term.scalar, term.word⟩

def mulPoly {Letter : Type} (p q : Poly Letter) : Poly Letter :=
  p.flatMap fun left =>
    q.map fun right =>
      ⟨left.scalar && right.scalar, left.word ++ right.word⟩

def coeff {Letter : Type} [DecidableEq Letter] :
    Poly Letter → Word Letter → Bool
  | [], _ => false
  | term :: rest, w =>
      Bool.xor (term.scalar && decide (term.word = w)) (coeff rest w)

/-- Semantic zero for a sparse F₂-polynomial. Duplicate word entries
cancel by XOR; no canonical list representation is assumed. -/
def polyZero {Letter : Type} [DecidableEq Letter] (p : Poly Letter) : Prop :=
  ∀ w : Word Letter, coeff p w = false

/-- Coefficientwise equality of sparse F₂-polynomials. -/
def PolyEq {Letter : Type} [DecidableEq Letter]
    (p q : Poly Letter) : Prop :=
  ∀ w : Word Letter, coeff p w = coeff q w

theorem mulPoly_nil_left {Letter : Type} (q : Poly Letter) :
    mulPoly [] q = [] := by
  rfl

theorem mulPoly_nil_right {Letter : Type} (q : Poly Letter) :
    mulPoly q [] = [] := by
  induction q with
  | nil => rfl
  | cons term rest ih => simp [mulPoly]

theorem mulPoly_one_left {Letter : Type} (q : Poly Letter) :
    mulPoly (singleton true []) q = q := by
  simp [mulPoly, singleton]

theorem mulPoly_one_right {Letter : Type} (q : Poly Letter) :
    mulPoly q (singleton true []) = q := by
  induction q with
  | nil => rfl
  | cons term rest ih => simp [mulPoly, singleton]

theorem mulPoly_addPoly_left {Letter : Type} (q r s : Poly Letter) :
    mulPoly (addPoly q r) s =
      addPoly (mulPoly q s) (mulPoly r s) := by
  simp [mulPoly, addPoly, List.flatMap_append]

theorem mulPoly_singleton_addPoly {Letter : Type}
    (a : Bool) (u : Word Letter) (q r : Poly Letter) :
    mulPoly (singleton a u) (addPoly q r) =
      addPoly (mulPoly (singleton a u) q) (mulPoly (singleton a u) r) := by
  simp [mulPoly, addPoly, singleton, List.map_append]

theorem mulPoly_singleton_assoc {Letter : Type}
    (a : Bool) (u : Word Letter) (q r : Poly Letter) :
    mulPoly (mulPoly (singleton a u) q) r =
      mulPoly (singleton a u) (mulPoly q r) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      simp [mulPoly, singleton, List.map_append, List.map_flatMap,
        List.flatMap_map, List.map_map, Function.comp_def,
        Bool.and_assoc, List.append_assoc]

theorem mulPoly_assoc {Letter : Type} (q r s : Poly Letter) :
    mulPoly (mulPoly q r) s = mulPoly q (mulPoly r s) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        mulPoly
            (mulPoly
              (addPoly (singleton term.scalar term.word) rest) r) s =
          mulPoly
            (addPoly (singleton term.scalar term.word) rest)
            (mulPoly r s)
      rw [mulPoly_addPoly_left, mulPoly_addPoly_left,
        mulPoly_addPoly_left, mulPoly_singleton_assoc, ih]

theorem mulPoly_singletons {Letter : Type}
    (a b : Bool) (u v : Word Letter) :
    mulPoly (singleton a u) (singleton b v) =
      singleton (a && b) (u ++ v) := by
  rfl

theorem coeff_addPoly {Letter : Type} [DecidableEq Letter]
    (p q : Poly Letter) (w : Word Letter) :
    coeff (addPoly p q) w = Bool.xor (coeff p w) (coeff q w) := by
  unfold addPoly
  induction p with
  | nil => simp [coeff]
  | cons term rest ih => simp [coeff, ih]

theorem coeff_scalePoly {Letter : Type} [DecidableEq Letter]
    (a : Bool) (p : Poly Letter) (w : Word Letter) :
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

/-! ## The abstract derivation extension -/

/-- Recursive characteristic-two Leibniz extension from letters to words. -/
def dWord {Letter : Type} (delta : Letter → Poly Letter) :
    Word Letter → Poly Letter
  | [] => []
  | a :: rest =>
      addPoly
        (mulPoly (delta a) (singleton true rest))
        (mulPoly (singleton true [a]) (dWord delta rest))

/-- F₂-linear extension from words to finite sparse polynomials. -/
def dPoly {Letter : Type} (delta : Letter → Poly Letter)
    (q : Poly Letter) : Poly Letter :=
  q.flatMap fun term => scalePoly term.scalar (dWord delta term.word)

theorem dWord_singleton {Letter : Type}
    (delta : Letter → Poly Letter) (a : Letter) :
    dWord delta [a] = delta a := by
  simp [dWord, addPoly, mulPoly_one_right, mulPoly_nil_right]

/-- The recursive extension satisfies the Leibniz rule on arbitrary words. -/
theorem dWord_append {Letter : Type}
    (delta : Letter → Poly Letter) (u v : Word Letter) :
    dWord delta (u ++ v) =
      addPoly
        (mulPoly (dWord delta u) (singleton true v))
        (mulPoly (singleton true u) (dWord delta v)) := by
  induction u with
  | nil => simp [dWord, addPoly, mulPoly_one_left, mulPoly_nil_left]
  | cons a u ih =>
      change dWord delta (a :: (u ++ v)) = _
      rw [dWord, ih, dWord]
      rw [mulPoly_addPoly_left]
      rw [mulPoly_singleton_addPoly]
      rw [mulPoly_assoc, mulPoly_assoc]
      rw [mulPoly_singletons]
      rw [← mulPoly_assoc (singleton true [a]) (singleton true u)]
      rw [mulPoly_singletons]
      simp [addPoly, List.append_assoc]

/-- Uniqueness of the word-level Leibniz extension. Any operation with
zero on the empty word, the same generator values, and the word Leibniz
rule agrees with dWord on every word. -/
theorem dWord_unique {Letter : Type}
    (delta : Letter → Poly Letter)
    (D : Word Letter → Poly Letter)
    (hNil : D [] = [])
    (hGenerator : ∀ a : Letter, D [a] = delta a)
    (hLeibniz : ∀ u v : Word Letter,
      D (u ++ v) =
        addPoly
          (mulPoly (D u) (singleton true v))
          (mulPoly (singleton true u) (D v)))
    (w : Word Letter) :
    D w = dWord delta w := by
  induction w with
  | nil => exact hNil
  | cons a rest ih =>
      have h := hLeibniz [a] rest
      simp only [List.singleton_append] at h
      rw [h, hGenerator a, ih]
      rfl

theorem dPoly_addPoly {Letter : Type}
    (delta : Letter → Poly Letter) (q r : Poly Letter) :
    dPoly delta (addPoly q r) =
      addPoly (dPoly delta q) (dPoly delta r) := by
  simp [dPoly, addPoly, List.flatMap_append]

theorem dPoly_singleton {Letter : Type}
    (delta : Letter → Poly Letter) (a : Bool) (u : Word Letter) :
    dPoly delta (singleton a u) = scalePoly a (dWord delta u) := by
  simp [dPoly, singleton]

theorem dPoly_cons {Letter : Type}
    (delta : Letter → Poly Letter) (term : Term Letter)
    (rest : Poly Letter) :
    dPoly delta (term :: rest) =
      addPoly (scalePoly term.scalar (dWord delta term.word))
        (dPoly delta rest) := by
  rfl

theorem mulPoly_cons {Letter : Type}
    (term : Term Letter) (rest q : Poly Letter) :
    mulPoly (term :: rest) q =
      addPoly (mulPoly (singleton term.scalar term.word) q)
        (mulPoly rest q) := by
  simp [mulPoly, addPoly, singleton]

theorem scalePoly_addPoly {Letter : Type}
    (a : Bool) (q r : Poly Letter) :
    scalePoly a (addPoly q r) =
      addPoly (scalePoly a q) (scalePoly a r) := by
  simp [scalePoly, addPoly, List.map_append]

theorem scalePoly_mulPoly_left {Letter : Type}
    (a : Bool) (q r : Poly Letter) :
    scalePoly a (mulPoly q r) = mulPoly (scalePoly a q) r := by
  simp [mulPoly, scalePoly, List.map_flatMap, List.flatMap_map,
    List.map_map, Function.comp_def, Bool.and_assoc]

theorem scalePoly_mulPoly_right {Letter : Type}
    (a : Bool) (q r : Poly Letter) :
    scalePoly a (mulPoly q r) = mulPoly q (scalePoly a r) := by
  simp [mulPoly, scalePoly, List.map_flatMap, List.map_map,
    Function.comp_def, Bool.and_left_comm]

theorem scalePoly_singleton {Letter : Type}
    (a b : Bool) (u : Word Letter) :
    scalePoly a (singleton b u) = singleton (a && b) u := by
  rfl

theorem scalePoly_true {Letter : Type} (q : Poly Letter) :
    scalePoly true q = q := by
  induction q with
  | nil => rfl
  | cons term rest ih => simp [scalePoly]

theorem singleton_eq_scalePoly_singleton_true
    {Letter : Type} (a : Bool) (u : Word Letter) :
    singleton a u = scalePoly a (singleton true u) := by
  simp [singleton, scalePoly]

theorem dPoly_scalePoly {Letter : Type}
    (delta : Letter → Poly Letter) (a : Bool) (q : Poly Letter) :
    dPoly delta (scalePoly a q) = scalePoly a (dPoly delta q) := by
  simp [dPoly, scalePoly, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def, Bool.and_assoc]

/-- Uniqueness of the F₂-linear extension once the derivative of every
word monomial has been fixed. -/
theorem dPoly_unique {Letter : Type}
    (delta : Letter → Poly Letter)
    (D : Poly Letter → Poly Letter)
    (hNil : D [] = [])
    (hAdd : ∀ q r : Poly Letter,
      D (addPoly q r) = addPoly (D q) (D r))
    (hScale : ∀ a : Bool, ∀ q : Poly Letter,
      D (scalePoly a q) = scalePoly a (D q))
    (hWord : ∀ w : Word Letter,
      D (singleton true w) = dWord delta w)
    (q : Poly Letter) :
    D q = dPoly delta q := by
  induction q with
  | nil => exact hNil
  | cons term rest ih =>
      change
        D (addPoly (singleton term.scalar term.word) rest) =
          addPoly
            (scalePoly term.scalar (dWord delta term.word))
            (dPoly delta rest)
      rw [hAdd, ih]
      rw [singleton_eq_scalePoly_singleton_true]
      rw [hScale, hWord]

theorem coeff_mulPoly_addPoly_right
    {Letter : Type} [DecidableEq Letter]
    (q r s : Poly Letter) (out : Word Letter) :
    coeff (mulPoly q (addPoly r s)) out =
      Bool.xor (coeff (mulPoly q r) out) (coeff (mulPoly q s) out) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      rw [mulPoly_cons, mulPoly_singleton_addPoly, coeff_addPoly,
        coeff_addPoly, ih, mulPoly_cons, mulPoly_cons,
        coeff_addPoly, coeff_addPoly]
      simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

theorem coeff_dPoly_mulPoly_right_singleton
    {Letter : Type} [DecidableEq Letter]
    (delta : Letter → Poly Letter) (q : Poly Letter)
    (v out : Word Letter) :
    coeff (dPoly delta (mulPoly q (singleton true v))) out =
      Bool.xor
        (coeff (mulPoly (dPoly delta q) (singleton true v)) out)
        (coeff (mulPoly q (dWord delta v)) out) := by
  induction q with
  | nil => simp [mulPoly_nil_left, dPoly, coeff]
  | cons term rest ih =>
      rw [mulPoly_cons, mulPoly_singletons]
      simp only [Bool.and_true]
      rw [dPoly_addPoly, dPoly_singleton, dWord_append,
        scalePoly_addPoly, scalePoly_mulPoly_left,
        scalePoly_mulPoly_left, scalePoly_singleton]
      simp only [Bool.and_true]
      rw [dPoly_cons, mulPoly_addPoly_left, mulPoly_cons]
      rw [coeff_addPoly, coeff_addPoly, coeff_addPoly, coeff_addPoly]
      rw [ih]
      simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

theorem coeff_dPoly_mulPoly_left_singleton
    {Letter : Type} [DecidableEq Letter]
    (delta : Letter → Poly Letter) (u : Word Letter)
    (q : Poly Letter) (out : Word Letter) :
    coeff (dPoly delta (mulPoly (singleton true u) q)) out =
      Bool.xor
        (coeff (mulPoly (dWord delta u) q) out)
        (coeff (mulPoly (singleton true u) (dPoly delta q)) out) := by
  induction q with
  | nil => simp [mulPoly_nil_right, dPoly, coeff]
  | cons term rest ih =>
      change
        coeff
            (dPoly delta
              (mulPoly (singleton true u)
                (addPoly (singleton term.scalar term.word) rest))) out = _
      rw [mulPoly_singleton_addPoly, dPoly_addPoly, mulPoly_singletons]
      simp only [Bool.true_and]
      rw [dPoly_singleton, dWord_append, scalePoly_addPoly,
        scalePoly_mulPoly_right, scalePoly_mulPoly_right,
        scalePoly_singleton]
      simp only [Bool.and_true]
      rw [dPoly_cons, mulPoly_singleton_addPoly]
      have hcons :
          term :: rest =
            addPoly (singleton term.scalar term.word) rest := rfl
      rw [hcons, coeff_addPoly, coeff_addPoly, coeff_addPoly,
        coeff_mulPoly_addPoly_right]
      rw [ih]
      simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

theorem coeff_dPoly_mulPoly_left_singleton_scaled
    {Letter : Type} [DecidableEq Letter]
    (delta : Letter → Poly Letter) (a : Bool) (u : Word Letter)
    (q : Poly Letter) (out : Word Letter) :
    coeff (dPoly delta (mulPoly (singleton a u) q)) out =
      Bool.xor
        (coeff (mulPoly (dPoly delta (singleton a u)) q) out)
        (coeff (mulPoly (singleton a u) (dPoly delta q)) out) := by
  rw [singleton_eq_scalePoly_singleton_true]
  rw [← scalePoly_mulPoly_left, dPoly_scalePoly, coeff_scalePoly]
  rw [dPoly_scalePoly]
  rw [← scalePoly_mulPoly_left, ← scalePoly_mulPoly_left]
  rw [coeff_scalePoly, coeff_scalePoly]
  rw [coeff_dPoly_mulPoly_left_singleton]
  rw [dPoly_singleton, scalePoly_true]
  rw [Bool.and_xor_distrib_left]

/-- The F₂-linear extension satisfies Leibniz on arbitrary finite sparse
polynomials, stated coefficientwise because sparse lists are not canonical. -/
theorem coeff_dPoly_mulPoly
    {Letter : Type} [DecidableEq Letter]
    (delta : Letter → Poly Letter) (q r : Poly Letter)
    (out : Word Letter) :
    coeff (dPoly delta (mulPoly q r)) out =
      Bool.xor
        (coeff (mulPoly (dPoly delta q) r) out)
        (coeff (mulPoly q (dPoly delta r)) out) := by
  induction q with
  | nil => simp [mulPoly_nil_left, dPoly, coeff]
  | cons term rest ih =>
      rw [mulPoly_cons, dPoly_addPoly, dPoly_cons,
        mulPoly_addPoly_left, mulPoly_cons]
      rw [coeff_addPoly, coeff_addPoly, coeff_addPoly]
      rw [coeff_dPoly_mulPoly_left_singleton_scaled, ih]
      rw [dPoly_singleton]
      simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

/-! ## Reindexing zero polynomials by injective word maps -/

def reword {Letter : Type}
    (f : Word Letter → Word Letter) (q : Poly Letter) : Poly Letter :=
  q.map fun term => ⟨term.scalar, f term.word⟩

theorem coeff_reword_image
    {Letter : Type} [DecidableEq Letter]
    (f : Word Letter → Word Letter) (hf : Function.Injective f)
    (q : Poly Letter) (u : Word Letter) :
    coeff (reword f q) (f u) = coeff q u := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        Bool.xor
            (term.scalar && decide (f term.word = f u))
            (coeff (reword f rest) (f u)) =
          Bool.xor
            (term.scalar && decide (term.word = u))
            (coeff rest u)
      rw [ih]
      simp [hf.eq_iff]

theorem coeff_reword_no_preimage
    {Letter : Type} [DecidableEq Letter]
    (f : Word Letter → Word Letter) (q : Poly Letter) (out : Word Letter)
    (hNoPreimage : ∀ u : Word Letter, f u ≠ out) :
    coeff (reword f q) out = false := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        Bool.xor
            (term.scalar && decide (f term.word = out))
            (coeff (reword f rest) out) = false
      rw [ih]
      simp [hNoPreimage]

theorem polyZero_reword_of_injective
    {Letter : Type} [DecidableEq Letter]
    (f : Word Letter → Word Letter) (hf : Function.Injective f)
    (q : Poly Letter) (hq : polyZero q) :
    polyZero (reword f q) := by
  intro out
  by_cases hPreimage : ∃ u : Word Letter, f u = out
  · rcases hPreimage with ⟨u, rfl⟩
    rw [coeff_reword_image f hf q u]
    exact hq u
  · apply coeff_reword_no_preimage f q out
    intro u hu
    exact hPreimage ⟨u, hu⟩

theorem mulPoly_right_singleton_eq_reword
    {Letter : Type} (q : Poly Letter) (v : Word Letter) :
    mulPoly q (singleton true v) = reword (fun u => u ++ v) q := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        { scalar := term.scalar && true, word := term.word ++ v } ::
            mulPoly rest (singleton true v) =
          { scalar := term.scalar, word := term.word ++ v } ::
            reword (fun u => u ++ v) rest
      simp only [Bool.and_true]
      rw [ih]

theorem mulPoly_left_singleton_eq_reword
    {Letter : Type} (u : Word Letter) (q : Poly Letter) :
    mulPoly (singleton true u) q = reword (fun v => u ++ v) q := by
  simp [mulPoly, singleton, reword]

theorem polyZero_mulPoly_right_singleton
    {Letter : Type} [DecidableEq Letter]
    (q : Poly Letter) (v : Word Letter) (hq : polyZero q) :
    polyZero (mulPoly q (singleton true v)) := by
  rw [mulPoly_right_singleton_eq_reword]
  apply polyZero_reword_of_injective (fun u => u ++ v)
  · intro left right h
    exact List.append_cancel_right h
  · exact hq

theorem polyZero_mulPoly_left_singleton
    {Letter : Type} [DecidableEq Letter]
    (u : Word Letter) (q : Poly Letter) (hq : polyZero q) :
    polyZero (mulPoly (singleton true u) q) := by
  rw [mulPoly_left_singleton_eq_reword]
  apply polyZero_reword_of_injective (fun v => u ++ v)
  · intro left right h
    exact List.append_cancel_left h
  · exact hq

theorem polyZero_scalePoly
    {Letter : Type} [DecidableEq Letter]
    (a : Bool) (q : Poly Letter) (hq : polyZero q) :
    polyZero (scalePoly a q) := by
  intro out
  rw [coeff_scalePoly, hq out]
  simp

/-! ## Characteristic-two second Leibniz and square-zero extension -/

/-- Applying the abstract extension twice to a concatenation leaves only
the endpoint squares. The two identical middle terms cancel in F₂. -/
theorem coeff_d2Word_append
    {Letter : Type} [DecidableEq Letter]
    (delta : Letter → Poly Letter) (u v out : Word Letter) :
    coeff (dPoly delta (dWord delta (u ++ v))) out =
      Bool.xor
        (coeff
          (mulPoly (dPoly delta (dWord delta u)) (singleton true v)) out)
        (coeff
          (mulPoly (singleton true u) (dPoly delta (dWord delta v))) out) := by
  rw [dWord_append, dPoly_addPoly, coeff_addPoly,
    coeff_dPoly_mulPoly_right_singleton,
    coeff_dPoly_mulPoly_left_singleton]
  generalize coeff (mulPoly (dWord delta u) (dWord delta v)) out = cross
  generalize
    coeff
      (mulPoly (dPoly delta (dWord delta u)) (singleton true v)) out =
        leftEnd
  generalize
    coeff
      (mulPoly (singleton true u) (dPoly delta (dWord delta v))) out =
        rightEnd
  cases cross <;> cases leftEnd <;> cases rightEnd <;> rfl

def SquareZeroOnGenerators
    {Letter : Type} [DecidableEq Letter]
    (delta : Letter → Poly Letter) : Prop :=
  ∀ a : Letter, polyZero (dPoly delta (delta a))

/-- Generatorwise square-zero propagates to every noncommutative word. -/
theorem d2Word_zero_of_squareZeroOnGenerators
    {Letter : Type} [DecidableEq Letter]
    (delta : Letter → Poly Letter)
    (hGenerators : SquareZeroOnGenerators delta)
    (w : Word Letter) :
    polyZero (dPoly delta (dWord delta w)) := by
  induction w with
  | nil =>
      intro out
      rfl
  | cons a rest ih =>
      intro out
      change coeff (dPoly delta (dWord delta ([a] ++ rest))) out = false
      rw [coeff_d2Word_append]
      have hLeft :
          polyZero
            (mulPoly (dPoly delta (dWord delta [a]))
              (singleton true rest)) := by
        rw [dWord_singleton]
        exact polyZero_mulPoly_right_singleton
          (dPoly delta (delta a)) rest (hGenerators a)
      have hRight :
          polyZero
            (mulPoly (singleton true [a])
              (dPoly delta (dWord delta rest))) :=
        polyZero_mulPoly_left_singleton [a]
          (dPoly delta (dWord delta rest)) ih
      rw [hLeft out, hRight out]
      rfl

/-- Generatorwise square-zero propagates to every finite sparse
F₂-polynomial over an arbitrary letter type. -/
theorem d2Poly_zero_of_squareZeroOnGenerators
    {Letter : Type} [DecidableEq Letter]
    (delta : Letter → Poly Letter)
    (hGenerators : SquareZeroOnGenerators delta)
    (q : Poly Letter) :
    polyZero (dPoly delta (dPoly delta q)) := by
  induction q with
  | nil =>
      intro out
      rfl
  | cons term rest ih =>
      rw [dPoly_cons, dPoly_addPoly, dPoly_scalePoly]
      intro out
      rw [coeff_addPoly]
      have hTerm :
          polyZero
            (scalePoly term.scalar
              (dPoly delta (dWord delta term.word))) :=
        polyZero_scalePoly term.scalar
          (dPoly delta (dWord delta term.word))
          (d2Word_zero_of_squareZeroOnGenerators
            delta hGenerators term.word)
      rw [hTerm out, ih out]
      rfl

end CodexAIGC.AbstractF2FreeDerivation
