import Mathlib.Logic.Function.Defs

/-!
Self-contained Koszul derivations on finite sparse noncommutative word
polynomials over an explicitly axiomatized commutative coefficient ring.

No Mathlib algebra hierarchy is imported.  `CoeffRing` lists the ordinary
commutative-ring identities used below (some derived identities are included
as redundant fields so the dependency boundary is mechanically visible).
These are structure hypotheses, not global axioms.
-/

namespace CodexAIGC.KoszulSparseDerivation

class CoeffRing (R : Type) extends Zero R, One R, Add R, Mul R, Neg R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_zero : ∀ a : R, a + 0 = a
  add_left_neg : ∀ a : R, (-a) + a = 0
  add_right_neg : ∀ a : R, a + (-a) = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  zero_mul : ∀ a : R, 0 * a = 0
  mul_zero : ∀ a : R, a * 0 = 0
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c
  neg_neg : ∀ a : R, -(-a) = a
  neg_add : ∀ a b : R, -(a + b) = (-a) + (-b)
  neg_mul : ∀ a b : R, -(a * b) = (-a) * b
  mul_neg : ∀ a b : R, -(a * b) = a * (-b)

section RingLemmas

variable {R : Type} [CoeffRing R]

theorem add_assoc' (a b c : R) : (a + b) + c = a + (b + c) :=
  CoeffRing.add_assoc a b c

theorem add_comm' (a b : R) : a + b = b + a :=
  CoeffRing.add_comm a b

theorem add_left_comm' (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← CoeffRing.add_assoc, CoeffRing.add_comm a b, CoeffRing.add_assoc]

theorem add_cross_cancel (a b : R) : ((a + b) + (-b)) = a := by
  rw [CoeffRing.add_assoc, CoeffRing.add_right_neg, CoeffRing.add_zero]

theorem add_neg_cross (a b : R) : ((a + (-b)) + b) = a := by
  rw [CoeffRing.add_assoc, CoeffRing.add_left_neg, CoeffRing.add_zero]

theorem add_four_middle (a b c d : R) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [CoeffRing.add_assoc, ← CoeffRing.add_assoc b c d,
    CoeffRing.add_comm b c, CoeffRing.add_assoc c b d,
    ← CoeffRing.add_assoc]

theorem mul_left_swap (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← CoeffRing.mul_assoc, CoeffRing.mul_comm a b, CoeffRing.mul_assoc]

def signed (p : Bool) (a : R) : R := if p then -a else a

@[simp] theorem signed_false (a : R) : signed false a = a := rfl
@[simp] theorem signed_true (a : R) : signed true a = -a := rfl

theorem signed_add (p : Bool) (a b : R) :
    signed p (a + b) = signed p a + signed p b := by
  cases p <;> simp [signed, CoeffRing.neg_add]

theorem signed_zero (p : Bool) : signed p (0 : R) = 0 := by
  cases p
  · rfl
  · have h := CoeffRing.add_left_neg (0 : R)
    rw [CoeffRing.add_zero] at h
    exact h

theorem signed_signed (p q : Bool) (a : R) :
    signed p (signed q a) = signed (Bool.xor p q) a := by
  cases p <;> cases q <;> simp [signed, CoeffRing.neg_neg]

theorem signed_not (p : Bool) (a : R) :
    signed (!p) a = -(signed p a) := by
  cases p <;> simp [signed, CoeffRing.neg_neg]

theorem signed_mul_left (p : Bool) (a b : R) :
    signed p (a * b) = (signed p a) * b := by
  cases p <;> simp [signed, CoeffRing.neg_mul]

theorem signed_mul_right (p : Bool) (a b : R) :
    signed p (a * b) = a * (signed p b) := by
  cases p <;> simp [signed, CoeffRing.mul_neg]

theorem bool_xor_not_left (p q : Bool) :
    Bool.xor (!p) q = !(Bool.xor p q) := by
  cases p <;> cases q <;> rfl

theorem bool_xor_not_right (p q : Bool) :
    Bool.xor p (!q) = !(Bool.xor p q) := by
  cases p <;> cases q <;> rfl

theorem bool_xor_self (p : Bool) : Bool.xor p p = false := by
  cases p <;> rfl

theorem signed_cross_zero (p : Bool) (a : R) :
    signed (!p) a + signed p a = 0 := by
  rw [signed_not, CoeffRing.add_left_neg]

theorem endpoint_signed_cross_cancel (p : Bool) (left cross right : R) :
    (left + signed (!p) cross) + (signed p cross + right) =
      left + right := by
  rw [CoeffRing.add_assoc]
  rw [← CoeffRing.add_assoc (signed (!p) cross) (signed p cross) right]
  rw [signed_cross_zero, CoeffRing.zero_add]

end RingLemmas

abbrev Word (Letter : Type) := List Letter

structure Term (R Letter : Type) where
  scalar : R
  word : Word Letter
deriving Repr

abbrev Poly (R Letter : Type) := List (Term R Letter)

def singleton {R Letter : Type} (a : R) (w : Word Letter) : Poly R Letter :=
  [⟨a, w⟩]

def addPoly {R Letter : Type} (p q : Poly R Letter) : Poly R Letter := p ++ q

def scalePoly {R Letter : Type} [Mul R]
    (a : R) (p : Poly R Letter) : Poly R Letter :=
  p.map fun term => ⟨a * term.scalar, term.word⟩

def signedPoly {R Letter : Type} [Neg R]
    (p : Bool) (q : Poly R Letter) : Poly R Letter :=
  q.map fun term => ⟨if p then -term.scalar else term.scalar, term.word⟩

def mulPoly {R Letter : Type} [Mul R]
    (p q : Poly R Letter) : Poly R Letter :=
  p.flatMap fun left =>
    q.map fun right => ⟨left.scalar * right.scalar, left.word ++ right.word⟩

def coeff {R Letter : Type} [Zero R] [Add R] [DecidableEq Letter] :
    Poly R Letter → Word Letter → R
  | [], _ => 0
  | term :: rest, w =>
      (if term.word = w then term.scalar else 0) + coeff rest w

def polyZero {R Letter : Type} [Zero R] [Add R] [DecidableEq Letter]
    (p : Poly R Letter) : Prop := ∀ w : Word Letter, coeff p w = 0

def PolyEq {R Letter : Type} [Zero R] [Add R] [DecidableEq Letter]
    (p q : Poly R Letter) : Prop := ∀ w : Word Letter, coeff p w = coeff q w

def wordParity {Letter : Type} (parity : Letter → Bool) : Word Letter → Bool
  | [] => false
  | a :: rest => Bool.xor (parity a) (wordParity parity rest)

/-- Bridge from an arbitrary natural grading to its parity.  All Koszul
theorems below may be instantiated with `natParity degree`. -/
def natParity {Letter : Type} (degree : Letter → Nat) (a : Letter) : Bool :=
  decide (degree a % 2 = 1)

theorem wordParity_append {Letter : Type} (parity : Letter → Bool)
    (u v : Word Letter) :
    wordParity parity (u ++ v) =
      Bool.xor (wordParity parity u) (wordParity parity v) := by
  induction u with
  | nil => simp [wordParity]
  | cons a u ih =>
      simp only [List.cons_append, wordParity, ih]
      cases parity a <;> cases wordParity parity u <;>
        cases wordParity parity v <;> rfl

section SparseAlgebra

variable {R Letter : Type} [CoeffRing R]

theorem coeff_addPoly [DecidableEq Letter]
    (p q : Poly R Letter) (w : Word Letter) :
    coeff (addPoly p q) w = coeff p w + coeff q w := by
  induction p with
  | nil => simp [addPoly, coeff, CoeffRing.zero_add]
  | cons term rest ih =>
      simp only [addPoly, List.cons_append, coeff]
      change
        (if term.word = w then term.scalar else 0) +
            coeff (addPoly rest q) w =
          ((if term.word = w then term.scalar else 0) + coeff rest w) +
            coeff q w
      rw [ih, CoeffRing.add_assoc]

theorem coeff_scalePoly [DecidableEq Letter]
    (a : R) (p : Poly R Letter) (w : Word Letter) :
    coeff (scalePoly a p) w = a * coeff p w := by
  induction p with
  | nil => simp [scalePoly, coeff, CoeffRing.mul_zero]
  | cons term rest ih =>
      simp only [scalePoly, List.map_cons, coeff]
      change
        (if term.word = w then a * term.scalar else 0) +
            coeff (scalePoly a rest) w =
          a * ((if term.word = w then term.scalar else 0) + coeff rest w)
      rw [ih, CoeffRing.left_distrib]
      split
      · rfl
      · rw [CoeffRing.mul_zero]

theorem coeff_signedPoly [DecidableEq Letter]
    (p : Bool) (q : Poly R Letter) (w : Word Letter) :
    coeff (signedPoly p q) w = signed p (coeff q w) := by
  induction q with
  | nil => simp [signedPoly, coeff, signed_zero]
  | cons term rest ih =>
      simp only [signedPoly, List.map_cons, coeff]
      change
        (if term.word = w then signed p term.scalar else 0) +
            coeff (signedPoly p rest) w =
          signed p ((if term.word = w then term.scalar else 0) + coeff rest w)
      rw [ih, signed_add]
      split
      · rfl
      · rw [signed_zero (R := R) p]

theorem signedPoly_addPoly (p : Bool) (q r : Poly R Letter) :
    signedPoly p (addPoly q r) =
      addPoly (signedPoly p q) (signedPoly p r) := by
  simp [signedPoly, addPoly, List.map_append]

theorem signedPoly_signedPoly (p q : Bool) (r : Poly R Letter) :
    signedPoly p (signedPoly q r) = signedPoly (Bool.xor p q) r := by
  induction r with
  | nil => rfl
  | cons term rest ih =>
      change
        { scalar := signed p (signed q term.scalar), word := term.word } ::
            signedPoly p (signedPoly q rest) =
          { scalar := signed (Bool.xor p q) term.scalar, word := term.word } ::
            signedPoly (Bool.xor p q) rest
      rw [signed_signed, ih]

theorem signedPoly_false (q : Poly R Letter) : signedPoly false q = q := by
  induction q with
  | nil => rfl
  | cons term rest ih => simp [signedPoly, ih]

theorem signedPoly_scalePoly (p : Bool) (a : R) (q : Poly R Letter) :
    signedPoly p (scalePoly a q) = scalePoly (signed p a) q := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      cases p <;>
        simp [scalePoly, signedPoly, CoeffRing.neg_mul, ih]

theorem mulPoly_nil_left (q : Poly R Letter) : mulPoly [] q = [] := rfl

theorem mulPoly_nil_right (q : Poly R Letter) : mulPoly q [] = [] := by
  induction q with
  | nil => rfl
  | cons term rest ih => simp [mulPoly, ih]

theorem mulPoly_one_left (q : Poly R Letter) :
    mulPoly (singleton 1 []) q = q := by
  induction q with
  | nil => rfl
  | cons term rest ih => simp [mulPoly, singleton, CoeffRing.one_mul]

theorem mulPoly_one_right (q : Poly R Letter) :
    mulPoly q (singleton 1 []) = q := by
  induction q with
  | nil => rfl
  | cons term rest ih => simp [mulPoly, singleton, CoeffRing.mul_one, ih]

theorem mulPoly_addPoly_left (q r s : Poly R Letter) :
    mulPoly (addPoly q r) s = addPoly (mulPoly q s) (mulPoly r s) := by
  simp [mulPoly, addPoly, List.flatMap_append]

theorem mulPoly_singleton_addPoly (a : R) (u : Word Letter)
    (q r : Poly R Letter) :
    mulPoly (singleton a u) (addPoly q r) =
      addPoly (mulPoly (singleton a u) q) (mulPoly (singleton a u) r) := by
  simp [mulPoly, singleton, addPoly, List.map_append]

theorem mulPoly_singleton_assoc (a : R) (u : Word Letter)
    (q r : Poly R Letter) :
    mulPoly (mulPoly (singleton a u) q) r =
      mulPoly (singleton a u) (mulPoly q r) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      simp [mulPoly, singleton, List.map_append, List.map_flatMap,
        List.flatMap_map, List.map_map, Function.comp_def,
        CoeffRing.mul_assoc, List.append_assoc, ih]

theorem mulPoly_assoc (q r s : Poly R Letter) :
    mulPoly (mulPoly q r) s = mulPoly q (mulPoly r s) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        mulPoly (mulPoly (addPoly (singleton term.scalar term.word) rest) r) s =
          mulPoly (addPoly (singleton term.scalar term.word) rest) (mulPoly r s)
      rw [mulPoly_addPoly_left, mulPoly_addPoly_left, mulPoly_addPoly_left,
        mulPoly_singleton_assoc, ih]

theorem mulPoly_singletons (a b : R) (u v : Word Letter) :
    mulPoly (singleton a u) (singleton b v) = singleton (a * b) (u ++ v) := rfl

theorem signedPoly_mulPoly_left (p : Bool) (q r : Poly R Letter) :
    signedPoly p (mulPoly q r) = mulPoly (signedPoly p q) r := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      cases p <;>
        simp [mulPoly, signedPoly, List.map_append, List.map_flatMap,
          List.flatMap_map, List.map_map, Function.comp_def,
          CoeffRing.neg_mul, ih]

theorem mulPoly_signedPoly_right (p : Bool) (q r : Poly R Letter) :
    mulPoly q (signedPoly p r) = signedPoly p (mulPoly q r) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      cases p <;>
        simp [mulPoly, signedPoly, List.map_append, List.map_flatMap,
          List.flatMap_map, List.map_map, Function.comp_def,
          CoeffRing.mul_neg, ih]

theorem scalePoly_addPoly (a : R) (q r : Poly R Letter) :
    scalePoly a (addPoly q r) =
      addPoly (scalePoly a q) (scalePoly a r) := by
  simp [scalePoly, addPoly, List.map_append]

theorem scalePoly_mulPoly_left (a : R) (q r : Poly R Letter) :
    scalePoly a (mulPoly q r) = mulPoly (scalePoly a q) r := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      simp [mulPoly, scalePoly, List.map_append, List.map_flatMap,
        List.flatMap_map, List.map_map, Function.comp_def,
        CoeffRing.mul_assoc, ih]

theorem scalePoly_mulPoly_right (a : R) (q r : Poly R Letter) :
    scalePoly a (mulPoly q r) = mulPoly q (scalePoly a r) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      simp [mulPoly, scalePoly, List.map_append, List.map_flatMap,
        List.flatMap_map, List.map_map, Function.comp_def,
        mul_left_swap, ih]

theorem scalePoly_signedPoly (a : R) (p : Bool) (q : Poly R Letter) :
    scalePoly a (signedPoly p q) = signedPoly p (scalePoly a q) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      cases p <;>
        simp [scalePoly, signedPoly, CoeffRing.mul_neg, ih]

theorem scalePoly_singleton (a b : R) (u : Word Letter) :
    scalePoly a (singleton b u) = singleton (a * b) u := rfl

theorem scalePoly_one (q : Poly R Letter) : scalePoly 1 q = q := by
  induction q with
  | nil => rfl
  | cons term rest ih => simp [scalePoly, CoeffRing.one_mul, ih]

theorem scalePoly_scalePoly (a b : R) (q : Poly R Letter) :
    scalePoly a (scalePoly b q) = scalePoly (a * b) q := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      simp [scalePoly, CoeffRing.mul_assoc, ih]

theorem mulPoly_scale_both (a b : R) (q r : Poly R Letter) :
    mulPoly (scalePoly a q) (scalePoly b r) =
      scalePoly (a * b) (mulPoly q r) := by
  rw [← scalePoly_mulPoly_right]
  rw [← scalePoly_mulPoly_left]
  rw [scalePoly_scalePoly, CoeffRing.mul_comm b a]

theorem singleton_eq_scalePoly_singleton_one (a : R) (u : Word Letter) :
    singleton a u = scalePoly a (singleton 1 u) := by
  rw [scalePoly_singleton, CoeffRing.mul_one]

theorem mulPoly_cons_sparse (term : Term R Letter)
    (rest q : Poly R Letter) :
    mulPoly (term :: rest) q =
      addPoly (mulPoly (singleton term.scalar term.word) q)
        (mulPoly rest q) := by
  simp [mulPoly, addPoly, singleton]

theorem coeff_mulPoly_addPoly_right [DecidableEq Letter]
    (q r s : Poly R Letter) (out : Word Letter) :
    coeff (mulPoly q (addPoly r s)) out =
      coeff (mulPoly q r) out + coeff (mulPoly q s) out := by
  induction q with
  | nil => simp [mulPoly_nil_left, coeff, CoeffRing.zero_add]
  | cons term rest ih =>
      rw [mulPoly_cons_sparse, mulPoly_singleton_addPoly, coeff_addPoly,
        coeff_addPoly, ih, mulPoly_cons_sparse, mulPoly_cons_sparse,
        coeff_addPoly, coeff_addPoly]
      exact add_four_middle (R := R) _ _ _ _

end SparseAlgebra

section Derivation

variable {R Letter : Type} [CoeffRing R]

def dWord (parity : Letter → Bool) (delta : Letter → Poly R Letter) :
    Word Letter → Poly R Letter
  | [] => []
  | a :: rest =>
      addPoly
        (mulPoly (delta a) (singleton 1 rest))
        (signedPoly (parity a)
          (mulPoly (singleton 1 [a]) (dWord parity delta rest)))

def dPoly (parity : Letter → Bool) (delta : Letter → Poly R Letter)
    (q : Poly R Letter) : Poly R Letter :=
  q.flatMap fun term => scalePoly term.scalar (dWord parity delta term.word)

theorem dWord_singleton (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (a : Letter) :
    dWord parity delta [a] = delta a := by
  simp [dWord, addPoly, mulPoly_one_right, mulPoly_nil_right,
    signedPoly, CoeffRing.one_mul]

theorem dPoly_addPoly (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (q r : Poly R Letter) :
    dPoly parity delta (addPoly q r) =
      addPoly (dPoly parity delta q) (dPoly parity delta r) := by
  simp [dPoly, addPoly, List.flatMap_append]

theorem dPoly_singleton (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (a : R) (u : Word Letter) :
    dPoly parity delta (singleton a u) =
      scalePoly a (dWord parity delta u) := by
  simp [dPoly, singleton]

theorem dPoly_cons (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (term : Term R Letter)
    (rest : Poly R Letter) :
    dPoly parity delta (term :: rest) =
      addPoly (scalePoly term.scalar (dWord parity delta term.word))
        (dPoly parity delta rest) := by
  rfl

theorem mulPoly_cons (term : Term R Letter) (rest q : Poly R Letter) :
    mulPoly (term :: rest) q =
      addPoly (mulPoly (singleton term.scalar term.word) q)
        (mulPoly rest q) := by
  simp [mulPoly, addPoly, singleton]

theorem dPoly_scalePoly (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (a : R) (q : Poly R Letter) :
    dPoly parity delta (scalePoly a q) =
      scalePoly a (dPoly parity delta q) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      simp [dPoly, scalePoly, List.map_append, List.map_flatMap,
        List.flatMap_map, List.map_map, Function.comp_def,
        CoeffRing.mul_assoc, ih]

theorem dPoly_signedPoly (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (p : Bool) (q : Poly R Letter) :
    dPoly parity delta (signedPoly p q) =
      signedPoly p (dPoly parity delta q) := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        scalePoly (signed p term.scalar) (dWord parity delta term.word) ++
            dPoly parity delta (signedPoly p rest) =
          signedPoly p
            (scalePoly term.scalar (dWord parity delta term.word) ++
              dPoly parity delta rest)
      rw [ih]
      change
        scalePoly (signed p term.scalar) (dWord parity delta term.word) ++
            signedPoly p (dPoly parity delta rest) =
          signedPoly p
            (addPoly
              (scalePoly term.scalar (dWord parity delta term.word))
              (dPoly parity delta rest))
      rw [signedPoly_addPoly]
      rw [signedPoly_scalePoly]
      rfl

def twistPoly (parity : Letter → Bool) (q : Poly R Letter) :
    Poly R Letter :=
  q.map fun term =>
    ⟨signed (wordParity parity term.word) term.scalar, term.word⟩

theorem twistPoly_singleton (parity : Letter → Bool)
    (a : R) (u : Word Letter) :
    twistPoly parity (singleton a u) =
      singleton (signed (wordParity parity u) a) u := by
  rfl

theorem twistPoly_cons (parity : Letter → Bool)
    (term : Term R Letter) (rest : Poly R Letter) :
    twistPoly parity (term :: rest) =
      { scalar := signed (wordParity parity term.word) term.scalar,
        word := term.word } :: twistPoly parity rest := by
  rfl

theorem twistPoly_addPoly (parity : Letter → Bool)
    (q r : Poly R Letter) :
    twistPoly parity (addPoly q r) =
      addPoly (twistPoly parity q) (twistPoly parity r) := by
  simp [twistPoly, addPoly, List.map_append]

theorem dWord_append (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (u v : Word Letter) :
    dWord parity delta (u ++ v) =
      addPoly
        (mulPoly (dWord parity delta u) (singleton 1 v))
        (signedPoly (wordParity parity u)
          (mulPoly (singleton 1 u) (dWord parity delta v))) := by
  induction u with
  | nil =>
      simpa [dWord, wordParity, addPoly, mulPoly_one_left,
        mulPoly_nil_left, signedPoly_false]
  | cons a u ih =>
      change dWord parity delta (a :: (u ++ v)) = _
      rw [dWord, ih, dWord]
      rw [mulPoly_singleton_addPoly]
      rw [signedPoly_addPoly]
      rw [mulPoly_addPoly_left]
      have hs : singleton (1 : R) (u ++ v) =
          mulPoly (singleton 1 u) (singleton 1 v) := by
        rw [mulPoly_singletons, CoeffRing.one_mul]
      rw [hs]
      rw [← mulPoly_assoc]
      rw [← mulPoly_assoc (singleton (1 : R) [a])
        (dWord parity delta u) (singleton 1 v)]
      rw [signedPoly_mulPoly_left]
      rw [mulPoly_signedPoly_right]
      simp only [CoeffRing.one_mul, List.append_assoc, List.singleton_append,
        wordParity]
      rw [signedPoly_signedPoly]
      rw [← mulPoly_assoc (singleton (1 : R) [a]) (singleton 1 u)]
      rw [mulPoly_singletons, CoeffRing.one_mul]
      simp only [addPoly, List.append_assoc, List.singleton_append]

/-- The signed Leibniz rule for two scalar word monomials, as an exact
sparse-list identity. -/
theorem dPoly_mulPoly_singletons (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (a b : R)
    (u v : Word Letter) :
    dPoly parity delta
        (mulPoly (singleton a u) (singleton b v)) =
      addPoly
        (mulPoly (dPoly parity delta (singleton a u))
          (singleton b v))
        (signedPoly (wordParity parity u)
          (mulPoly (singleton a u)
            (dPoly parity delta (singleton b v)))) := by
  rw [mulPoly_singletons, dPoly_singleton, dWord_append,
    scalePoly_addPoly]
  rw [dPoly_singleton, dPoly_singleton]
  rw [singleton_eq_scalePoly_singleton_one a,
    singleton_eq_scalePoly_singleton_one b]
  rw [mulPoly_scale_both, mulPoly_scale_both]
  rw [scalePoly_signedPoly]

/-- Signed Leibniz for a scalar word monomial times an arbitrary finite
sparse polynomial. -/
theorem coeff_dPoly_mulPoly_left_singleton [DecidableEq Letter]
    (parity : Letter → Bool) (delta : Letter → Poly R Letter)
    (a : R) (u : Word Letter) (q : Poly R Letter)
    (out : Word Letter) :
    coeff (dPoly parity delta (mulPoly (singleton a u) q)) out =
      coeff (mulPoly (dPoly parity delta (singleton a u)) q) out +
        coeff
          (mulPoly (twistPoly parity (singleton a u))
            (dPoly parity delta q)) out := by
  induction q with
  | nil =>
      simp [mulPoly_nil_right, dPoly, coeff, CoeffRing.zero_add,
        twistPoly]
  | cons term rest ih =>
      have hcons : term :: rest =
          addPoly (singleton term.scalar term.word) rest := rfl
      rw [hcons, mulPoly_singleton_addPoly, dPoly_addPoly, coeff_addPoly]
      rw [dPoly_mulPoly_singletons]
      rw [signedPoly_mulPoly_left, twistPoly_singleton]
      rw [coeff_addPoly, ih]
      rw [coeff_mulPoly_addPoly_right]
      rw [dPoly_addPoly, mulPoly_singleton_addPoly, coeff_addPoly]
      exact add_four_middle (R := R) _ _ _ _

/-- The full finite-sparse Koszul Leibniz rule. `twistPoly` applies
`(-1)^|word|` term by term, so the statement also covers inhomogeneous
polynomials. -/
theorem coeff_dPoly_mulPoly [DecidableEq Letter]
    (parity : Letter → Bool) (delta : Letter → Poly R Letter)
    (q r : Poly R Letter) (out : Word Letter) :
    coeff (dPoly parity delta (mulPoly q r)) out =
      coeff (mulPoly (dPoly parity delta q) r) out +
        coeff (mulPoly (twistPoly parity q) (dPoly parity delta r)) out := by
  induction q with
  | nil =>
      simp [mulPoly_nil_left, dPoly, coeff, CoeffRing.zero_add,
        twistPoly]
  | cons term rest ih =>
      rw [mulPoly_cons, dPoly_addPoly, coeff_addPoly]
      rw [coeff_dPoly_mulPoly_left_singleton, ih]
      rw [dPoly_cons, mulPoly_addPoly_left, coeff_addPoly]
      change
        _ = _ + coeff
          (mulPoly
            (addPoly
              (twistPoly parity (singleton term.scalar term.word))
              (twistPoly parity rest))
            (dPoly parity delta r)) out
      rw [mulPoly_addPoly_left, coeff_addPoly]
      rw [dPoly_singleton]
      exact add_four_middle (R := R) _ _ _ _

def OddGeneratorMap (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) : Prop :=
  ∀ a : Letter, ∀ term : Term R Letter,
    term ∈ delta a → wordParity parity term.word = !(parity a)

def Homogeneous (parity : Letter → Bool) (p : Bool)
    (q : Poly R Letter) : Prop :=
  ∀ term : Term R Letter, term ∈ q → wordParity parity term.word = p

theorem homogeneous_addPoly (parity : Letter → Bool) (p : Bool)
    {q r : Poly R Letter}
    (hq : Homogeneous parity p q) (hr : Homogeneous parity p r) :
    Homogeneous parity p (addPoly q r) := by
  intro term h
  rcases List.mem_append.mp h with h | h
  · exact hq term h
  · exact hr term h

theorem homogeneous_signedPoly (parity : Letter → Bool) (p s : Bool)
    {q : Poly R Letter} (hq : Homogeneous parity p q) :
    Homogeneous parity p (signedPoly s q) := by
  intro term h
  simp only [signedPoly, List.mem_map] at h
  rcases h with ⟨source, hsource, rfl⟩
  exact hq source hsource

theorem homogeneous_scalePoly (parity : Letter → Bool) (p : Bool)
    (a : R) {q : Poly R Letter} (hq : Homogeneous parity p q) :
    Homogeneous parity p (scalePoly a q) := by
  intro term h
  simp only [scalePoly, List.mem_map] at h
  rcases h with ⟨source, hsource, rfl⟩
  exact hq source hsource

theorem homogeneous_mulPoly (parity : Letter → Bool) (p q : Bool)
    {u v : Poly R Letter}
    (hu : Homogeneous parity p u) (hv : Homogeneous parity q v) :
    Homogeneous parity (Bool.xor p q) (mulPoly u v) := by
  intro term h
  simp only [mulPoly, List.mem_flatMap, List.mem_map] at h
  rcases h with ⟨left, hleft, right, hright, rfl⟩
  rw [wordParity_append, hu left hleft, hv right hright]

theorem homogeneous_singleton (parity : Letter → Bool) (w : Word Letter) :
    Homogeneous parity (wordParity parity w) (singleton (1 : R) w) := by
  intro term h
  simp only [singleton, List.mem_cons, List.not_mem_nil] at h
  rcases h with h | h
  · cases h
    rfl
  · contradiction

theorem dWord_homogeneous (parity : Letter → Bool)
    (delta : Letter → Poly R Letter)
    (hdelta : OddGeneratorMap parity delta) (w : Word Letter) :
    Homogeneous parity (!(wordParity parity w)) (dWord parity delta w) := by
  induction w with
  | nil =>
      intro term h
      simp [dWord] at h
  | cons a rest ih =>
      apply homogeneous_addPoly parity (!(wordParity parity (a :: rest)))
      · have hleft := homogeneous_mulPoly parity (!(parity a))
          (wordParity parity rest) (hdelta a)
          (homogeneous_singleton parity rest)
        intro term h
        have hp := hleft term h
        rw [bool_xor_not_left] at hp
        simpa only [wordParity] using hp
      · apply homogeneous_signedPoly
        have hs : Homogeneous parity (parity a)
            (singleton (1 : R) [a]) := by
          simpa [wordParity] using (homogeneous_singleton
            (R := R) parity [a])
        have hright := homogeneous_mulPoly parity (parity a)
          (!(wordParity parity rest))
          hs ih
        intro term h
        have hp := hright term h
        rw [bool_xor_not_right] at hp
        simpa only [wordParity] using hp

theorem signedPoly_of_homogeneous (parity : Letter → Bool) (p : Bool)
    {q : Poly R Letter} (hq : Homogeneous parity p q) :
    (q.map fun term =>
      ⟨signed (wordParity parity term.word) term.scalar, term.word⟩) =
      signedPoly p q := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      have ht := hq term (List.mem_cons_self)
      have hr : Homogeneous parity p rest := by
        intro source hs
        exact hq source (List.mem_cons_of_mem term hs)
      simp only [List.map_cons, signedPoly]
      rw [ht]
      congr 1
      exact ih hr

theorem twistPoly_eq_signedPoly_of_homogeneous
    (parity : Letter → Bool) (p : Bool) {q : Poly R Letter}
    (hq : Homogeneous parity p q) :
    twistPoly parity q = signedPoly p q := by
  exact signedPoly_of_homogeneous parity p hq

/-! ## Second Leibniz and square-zero propagation -/

/-- Applying the Koszul derivation twice to a word concatenation leaves
only the two endpoint squares.  The two middle terms have coefficients
`(-1)^(|u|+1)` and `(-1)^|u|`, hence cancel in every coefficient ring. -/
theorem coeff_d2Word_append [DecidableEq Letter]
    (parity : Letter → Bool) (delta : Letter → Poly R Letter)
    (hdelta : OddGeneratorMap parity delta)
    (u v out : Word Letter) :
    coeff (dPoly parity delta (dWord parity delta (u ++ v))) out =
      coeff
          (mulPoly (dPoly parity delta (dWord parity delta u))
            (singleton 1 v)) out +
        coeff
          (mulPoly (singleton 1 u)
            (dPoly parity delta (dWord parity delta v))) out := by
  rw [dWord_append, dPoly_addPoly, coeff_addPoly,
    dPoly_signedPoly, coeff_signedPoly]
  rw [coeff_dPoly_mulPoly, dPoly_singleton, scalePoly_one]
  rw [coeff_dPoly_mulPoly, dPoly_singleton, scalePoly_one]
  have hdu : Homogeneous parity (!(wordParity parity u))
      (dWord parity delta u) := dWord_homogeneous parity delta hdelta u
  have hsu : Homogeneous parity (wordParity parity u)
      (singleton (1 : R) u) := homogeneous_singleton parity u
  rw [twistPoly_eq_signedPoly_of_homogeneous parity
    (!(wordParity parity u)) hdu]
  rw [twistPoly_eq_signedPoly_of_homogeneous parity
    (wordParity parity u) hsu]
  rw [← signedPoly_mulPoly_left, coeff_signedPoly]
  rw [← signedPoly_mulPoly_left, coeff_signedPoly]
  rw [signed_add]
  rw [signed_signed, bool_xor_self, signed_false]
  exact endpoint_signed_cross_cancel (R := R)
    (wordParity parity u) _ _ _

def reword (f : Word Letter → Word Letter) (q : Poly R Letter) :
    Poly R Letter := q.map fun term => ⟨term.scalar, f term.word⟩

theorem coeff_reword_image [DecidableEq Letter]
    (f : Word Letter → Word Letter) (hf : Function.Injective f)
    (q : Poly R Letter) (u : Word Letter) :
    coeff (reword f q) (f u) = coeff q u := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        (if f term.word = f u then term.scalar else 0) +
            coeff (reword f rest) (f u) =
          (if term.word = u then term.scalar else 0) + coeff rest u
      rw [ih]
      by_cases h : term.word = u
      · simp [h]
      · have h' : f term.word ≠ f u := fun eq => h (hf eq)
        simp [h, h']

theorem coeff_reword_no_preimage [DecidableEq Letter]
    (f : Word Letter → Word Letter) (q : Poly R Letter)
    (out : Word Letter) (hNoPreimage : ∀ u, f u ≠ out) :
    coeff (reword f q) out = 0 := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        (if f term.word = out then term.scalar else 0) +
            coeff (reword f rest) out = 0
      rw [ih]
      simp [hNoPreimage, CoeffRing.zero_add]

theorem polyZero_reword_of_injective [DecidableEq Letter]
    (f : Word Letter → Word Letter) (hf : Function.Injective f)
    (q : Poly R Letter) (hq : polyZero q) :
    polyZero (reword f q) := by
  intro out
  by_cases hPreimage : ∃ u, f u = out
  · rcases hPreimage with ⟨u, rfl⟩
    rw [coeff_reword_image f hf q u]
    exact hq u
  · apply coeff_reword_no_preimage f q out
    intro u hu
    exact hPreimage ⟨u, hu⟩

theorem mulPoly_right_singleton_eq_reword (q : Poly R Letter)
    (v : Word Letter) :
    mulPoly q (singleton 1 v) = reword (fun u => u ++ v) q := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      change
        { scalar := term.scalar * 1, word := term.word ++ v } ::
            mulPoly rest (singleton 1 v) =
          { scalar := term.scalar, word := term.word ++ v } ::
            reword (fun u => u ++ v) rest
      rw [CoeffRing.mul_one, ih]

theorem mulPoly_left_singleton_eq_reword (u : Word Letter)
    (q : Poly R Letter) :
    mulPoly (singleton 1 u) q = reword (fun v => u ++ v) q := by
  induction q with
  | nil => rfl
  | cons term rest ih =>
      simp [mulPoly, singleton, reword, CoeffRing.one_mul, ih]

theorem polyZero_mulPoly_right_singleton [DecidableEq Letter]
    (q : Poly R Letter) (v : Word Letter) (hq : polyZero q) :
    polyZero (mulPoly q (singleton 1 v)) := by
  rw [mulPoly_right_singleton_eq_reword]
  exact polyZero_reword_of_injective (fun u => u ++ v)
    (fun _ _ h => List.append_cancel_right h) q hq

theorem polyZero_mulPoly_left_singleton [DecidableEq Letter]
    (u : Word Letter) (q : Poly R Letter) (hq : polyZero q) :
    polyZero (mulPoly (singleton 1 u) q) := by
  rw [mulPoly_left_singleton_eq_reword]
  exact polyZero_reword_of_injective (fun v => u ++ v)
    (fun _ _ h => List.append_cancel_left h) q hq

theorem polyZero_scalePoly [DecidableEq Letter]
    (a : R) (q : Poly R Letter) (hq : polyZero q) :
    polyZero (scalePoly a q) := by
  intro out
  rw [coeff_scalePoly, hq out, CoeffRing.mul_zero]

def SquareZeroOnGenerators [DecidableEq Letter]
    (parity : Letter → Bool) (delta : Letter → Poly R Letter) : Prop :=
  ∀ a : Letter, polyZero (dPoly parity delta (delta a))

/-- Generatorwise square-zero propagates to every word, over every
`CoeffRing`, provided the generator map is odd homogeneous. -/
theorem d2Word_zero_of_squareZeroOnGenerators [DecidableEq Letter]
    (parity : Letter → Bool) (delta : Letter → Poly R Letter)
    (hOdd : OddGeneratorMap parity delta)
    (hGenerators : SquareZeroOnGenerators parity delta)
    (w : Word Letter) :
    polyZero (dPoly parity delta (dWord parity delta w)) := by
  induction w with
  | nil =>
      intro out
      rfl
  | cons a rest ih =>
      intro out
      change coeff
        (dPoly parity delta (dWord parity delta ([a] ++ rest))) out = 0
      rw [coeff_d2Word_append parity delta hOdd]
      have hLeft : polyZero
          (mulPoly (dPoly parity delta (dWord parity delta [a]))
            (singleton 1 rest)) := by
        rw [dWord_singleton]
        exact polyZero_mulPoly_right_singleton
          (dPoly parity delta (delta a)) rest (hGenerators a)
      have hRight : polyZero
          (mulPoly (singleton 1 [a])
            (dPoly parity delta (dWord parity delta rest))) :=
        polyZero_mulPoly_left_singleton [a]
          (dPoly parity delta (dWord parity delta rest)) ih
      rw [hLeft out, hRight out, CoeffRing.zero_add]

/-- Generatorwise square-zero propagates to every finite sparse word
polynomial. -/
theorem d2Poly_zero_of_squareZeroOnGenerators [DecidableEq Letter]
    (parity : Letter → Bool) (delta : Letter → Poly R Letter)
    (hOdd : OddGeneratorMap parity delta)
    (hGenerators : SquareZeroOnGenerators parity delta)
    (q : Poly R Letter) :
    polyZero (dPoly parity delta (dPoly parity delta q)) := by
  induction q with
  | nil =>
      intro out
      rfl
  | cons term rest ih =>
      rw [dPoly_cons, dPoly_addPoly, dPoly_scalePoly]
      intro out
      rw [coeff_addPoly]
      have hTerm : polyZero
          (scalePoly term.scalar
            (dPoly parity delta (dWord parity delta term.word))) :=
        polyZero_scalePoly term.scalar
          (dPoly parity delta (dWord parity delta term.word))
          (d2Word_zero_of_squareZeroOnGenerators
            parity delta hOdd hGenerators term.word)
      rw [hTerm out, ih out, CoeffRing.zero_add]

end Derivation

end CodexAIGC.KoszulSparseDerivation
