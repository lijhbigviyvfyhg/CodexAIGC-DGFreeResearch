import CodexAIGC.KoszulSparseDerivation

/-!
Coefficientwise quotient of the finite sparse noncommutative word model.

This file deliberately uses only Lean 4.31 core plus the frozen
`CodexAIGC.KoszulSparseDerivation` module.  In particular it does not rely on
Mathlib's `FreeAlgebra`, `Finsupp`, or algebra hierarchy.
-/

namespace CodexAIGC.TensorQuotient

open CodexAIGC.KoszulSparseDerivation

section KernelIdeal

variable {R Letter : Type} [CoeffRing R] [DecidableEq Letter]

theorem polyEq_refl (p : Poly R Letter) : PolyEq p p := by
  intro w
  rfl

theorem polyEq_symm {p q : Poly R Letter} (h : PolyEq p q) : PolyEq q p := by
  intro w
  exact (h w).symm

theorem polyEq_trans {p q s : Poly R Letter}
    (hpq : PolyEq p q) (hqs : PolyEq q s) : PolyEq p s := by
  intro w
  exact (hpq w).trans (hqs w)

def coefficientSetoid : Setoid (Poly R Letter) where
  r := PolyEq
  iseqv := ⟨polyEq_refl, polyEq_symm, polyEq_trans⟩

theorem eq_of_add_neg_eq_zero {a b : R} (h : a + (-b) = 0) : a = b := by
  calc
    a = a + 0 := (CoeffRing.add_zero a).symm
    _ = a + ((-b) + b) := by rw [CoeffRing.add_left_neg]
    _ = (a + (-b)) + b := (CoeffRing.add_assoc a (-b) b).symm
    _ = 0 + b := by rw [h]
    _ = b := CoeffRing.zero_add b

theorem polyZero_empty : polyZero ([] : Poly R Letter) := by
  intro w
  rfl

theorem polyZero_addPoly {p q : Poly R Letter}
    (hp : polyZero p) (hq : polyZero q) : polyZero (addPoly p q) := by
  intro w
  rw [coeff_addPoly, hp w, hq w, CoeffRing.zero_add]

theorem polyZero_signedPoly (s : Bool) {p : Poly R Letter}
    (hp : polyZero p) : polyZero (signedPoly s p) := by
  intro w
  rw [coeff_signedPoly, hp w, signed_zero]

theorem polyZero_difference_of_polyEq {p q : Poly R Letter}
    (h : PolyEq p q) : polyZero (addPoly p (signedPoly true q)) := by
  intro w
  rw [coeff_addPoly, coeff_signedPoly, signed_true, h w,
    CoeffRing.add_right_neg]

theorem polyEq_of_polyZero_difference {p q : Poly R Letter}
    (h : polyZero (addPoly p (signedPoly true q))) : PolyEq p q := by
  intro w
  have hw := h w
  rw [coeff_addPoly, coeff_signedPoly, signed_true] at hw
  exact eq_of_add_neg_eq_zero hw

/-- The coefficient kernel is stable under multiplication on the right by
an arbitrary finite sparse polynomial.  The proof reduces to the frozen
injective-reword theorem for a single right word, then inducts over the
right-hand sparse list. -/
theorem polyZero_mulPoly_right {p : Poly R Letter} (q : Poly R Letter)
    (hp : polyZero p) : polyZero (mulPoly p q) := by
  induction q with
  | nil =>
      rw [mulPoly_nil_right]
      exact polyZero_empty
  | cons term rest ih =>
      have hsingle : polyZero
          (mulPoly p (singleton term.scalar term.word)) := by
        rw [singleton_eq_scalePoly_singleton_one]
        rw [← scalePoly_mulPoly_right]
        exact polyZero_scalePoly term.scalar
          (mulPoly p (singleton 1 term.word))
          (polyZero_mulPoly_right_singleton p term.word hp)
      intro out
      change coeff
        (mulPoly p
          (addPoly (singleton term.scalar term.word) rest)) out = 0
      rw [coeff_mulPoly_addPoly_right, hsingle out, ih out,
        CoeffRing.zero_add]

/-- The coefficient kernel is stable under multiplication on the left by
an arbitrary finite sparse polynomial. -/
theorem polyZero_mulPoly_left (p : Poly R Letter) {q : Poly R Letter}
    (hq : polyZero q) : polyZero (mulPoly p q) := by
  induction p with
  | nil =>
      rw [mulPoly_nil_left]
      exact polyZero_empty
  | cons term rest ih =>
      have hsingle : polyZero
          (mulPoly (singleton term.scalar term.word) q) := by
        rw [singleton_eq_scalePoly_singleton_one]
        rw [← scalePoly_mulPoly_left]
        exact polyZero_scalePoly term.scalar
          (mulPoly (singleton 1 term.word) q)
          (polyZero_mulPoly_left_singleton term.word q hq)
      rw [show term :: rest =
        addPoly (singleton term.scalar term.word) rest from rfl]
      rw [mulPoly_addPoly_left]
      exact polyZero_addPoly hsingle ih

theorem polyEq_addPoly {p p' q q' : Poly R Letter}
    (hp : PolyEq p p') (hq : PolyEq q q') :
    PolyEq (addPoly p q) (addPoly p' q') := by
  intro w
  rw [coeff_addPoly, coeff_addPoly, hp w, hq w]

theorem polyEq_signedPoly (s : Bool) {p q : Poly R Letter}
    (h : PolyEq p q) : PolyEq (signedPoly s p) (signedPoly s q) := by
  intro w
  rw [coeff_signedPoly, coeff_signedPoly, h w]

theorem polyEq_mulPoly_left {p p' : Poly R Letter} (q : Poly R Letter)
    (h : PolyEq p p') : PolyEq (mulPoly p q) (mulPoly p' q) := by
  have hdiff := polyZero_difference_of_polyEq h
  have hmul := polyZero_mulPoly_right q hdiff
  apply polyEq_of_polyZero_difference
  intro w
  have hw := hmul w
  rw [mulPoly_addPoly_left, coeff_addPoly,
    ← signedPoly_mulPoly_left, coeff_signedPoly] at hw
  simpa [coeff_addPoly, coeff_signedPoly] using hw

theorem polyEq_mulPoly_right (p : Poly R Letter) {q q' : Poly R Letter}
    (h : PolyEq q q') : PolyEq (mulPoly p q) (mulPoly p q') := by
  have hdiff := polyZero_difference_of_polyEq h
  have hmul := polyZero_mulPoly_left p hdiff
  apply polyEq_of_polyZero_difference
  intro w
  have hw := hmul w
  rw [coeff_mulPoly_addPoly_right,
    mulPoly_signedPoly_right, coeff_signedPoly] at hw
  simpa [coeff_addPoly, coeff_signedPoly] using hw

theorem polyEq_mulPoly {p p' q q' : Poly R Letter}
    (hp : PolyEq p p') (hq : PolyEq q q') :
    PolyEq (mulPoly p q) (mulPoly p' q') := by
  exact polyEq_trans (polyEq_mulPoly_left q hp)
    (polyEq_mulPoly_right p' hq)

end KernelIdeal

section QuotientAlgebra

variable {R Letter : Type} [CoeffRing R] [DecidableEq Letter]

abbrev TensorQuot (R Letter : Type) [CoeffRing R] [DecidableEq Letter] :=
  Quotient (coefficientSetoid (R := R) (Letter := Letter))

def classOf (p : Poly R Letter) : TensorQuot R Letter :=
  Quotient.mk (coefficientSetoid (R := R) (Letter := Letter)) p

theorem classOf_eq {p q : Poly R Letter} (h : PolyEq p q) :
    classOf p = classOf q := Quotient.sound h

def quotientZero : TensorQuot R Letter := classOf []

def quotientOne : TensorQuot R Letter := classOf (singleton 1 [])

def quotientAdd (x y : TensorQuot R Letter) : TensorQuot R Letter :=
  Quotient.liftOn₂ x y
    (fun p q => classOf (addPoly p q))
    (by
      intro p q p' q' hp hq
      exact classOf_eq (polyEq_addPoly hp hq))

def quotientNeg (x : TensorQuot R Letter) : TensorQuot R Letter :=
  Quotient.liftOn x
    (fun p => classOf (signedPoly true p))
    (by
      intro p q h
      exact classOf_eq (polyEq_signedPoly true h))

def quotientMul (x y : TensorQuot R Letter) : TensorQuot R Letter :=
  Quotient.liftOn₂ x y
    (fun p q => classOf (mulPoly p q))
    (by
      intro p q p' q' hp hq
      exact classOf_eq (polyEq_mulPoly hp hq))

instance : Zero (TensorQuot R Letter) := ⟨quotientZero⟩
instance : One (TensorQuot R Letter) := ⟨quotientOne⟩
instance : Add (TensorQuot R Letter) := ⟨quotientAdd⟩
instance : Neg (TensorQuot R Letter) := ⟨quotientNeg⟩
instance : Mul (TensorQuot R Letter) := ⟨quotientMul⟩

@[simp] theorem classOf_zero : classOf ([] : Poly R Letter) = 0 := rfl

@[simp] theorem classOf_one :
    classOf (singleton (1 : R) ([] : Word Letter)) = 1 := rfl

@[simp] theorem classOf_add (p q : Poly R Letter) :
    classOf (addPoly p q) = classOf p + classOf q := rfl

@[simp] theorem classOf_neg (p : Poly R Letter) :
    classOf (signedPoly true p) = -classOf p := rfl

@[simp] theorem classOf_mul (p q : Poly R Letter) :
    classOf (mulPoly p q) = classOf p * classOf q := rfl

theorem quotient_add_assoc (x y z : TensorQuot R Letter) :
    (x + y) + z = x + (y + z) := by
  refine Quotient.inductionOn x ?_
  intro p
  refine Quotient.inductionOn y ?_
  intro q
  refine Quotient.inductionOn z ?_
  intro s
  apply classOf_eq
  intro w
  rw [coeff_addPoly, coeff_addPoly, coeff_addPoly, coeff_addPoly,
    CoeffRing.add_assoc]

theorem quotient_add_comm (x y : TensorQuot R Letter) : x + y = y + x := by
  refine Quotient.inductionOn x ?_
  intro p
  refine Quotient.inductionOn y ?_
  intro q
  apply classOf_eq
  intro w
  rw [coeff_addPoly, coeff_addPoly, CoeffRing.add_comm]

theorem quotient_zero_add (x : TensorQuot R Letter) : 0 + x = x := by
  refine Quotient.inductionOn x ?_
  intro p
  rfl

theorem quotient_add_zero (x : TensorQuot R Letter) : x + 0 = x := by
  refine Quotient.inductionOn x ?_
  intro p
  apply classOf_eq
  intro w
  rw [coeff_addPoly]
  exact CoeffRing.add_zero _

theorem quotient_add_left_neg (x : TensorQuot R Letter) : -x + x = 0 := by
  refine Quotient.inductionOn x ?_
  intro p
  apply classOf_eq
  intro w
  rw [coeff_addPoly, coeff_signedPoly, signed_true,
    CoeffRing.add_left_neg]
  rfl

theorem quotient_add_right_neg (x : TensorQuot R Letter) : x + -x = 0 := by
  rw [quotient_add_comm]
  exact quotient_add_left_neg x

theorem quotient_mul_assoc (x y z : TensorQuot R Letter) :
    (x * y) * z = x * (y * z) := by
  refine Quotient.inductionOn x ?_
  intro p
  refine Quotient.inductionOn y ?_
  intro q
  refine Quotient.inductionOn z ?_
  intro s
  exact congrArg classOf (mulPoly_assoc p q s)

theorem quotient_one_mul (x : TensorQuot R Letter) : 1 * x = x := by
  refine Quotient.inductionOn x ?_
  intro p
  exact congrArg classOf (mulPoly_one_left p)

theorem quotient_mul_one (x : TensorQuot R Letter) : x * 1 = x := by
  refine Quotient.inductionOn x ?_
  intro p
  exact congrArg classOf (mulPoly_one_right p)

theorem quotient_zero_mul (x : TensorQuot R Letter) : 0 * x = 0 := by
  refine Quotient.inductionOn x ?_
  intro p
  rfl

theorem quotient_mul_zero (x : TensorQuot R Letter) : x * 0 = 0 := by
  refine Quotient.inductionOn x ?_
  intro p
  exact congrArg classOf (mulPoly_nil_right p)

theorem quotient_left_distrib (x y z : TensorQuot R Letter) :
    x * (y + z) = x * y + x * z := by
  refine Quotient.inductionOn x ?_
  intro p
  refine Quotient.inductionOn y ?_
  intro q
  refine Quotient.inductionOn z ?_
  intro s
  apply classOf_eq
  intro w
  rw [coeff_addPoly]
  exact coeff_mulPoly_addPoly_right p q s w

theorem quotient_right_distrib (x y z : TensorQuot R Letter) :
    (x + y) * z = x * z + y * z := by
  refine Quotient.inductionOn x ?_
  intro p
  refine Quotient.inductionOn y ?_
  intro q
  refine Quotient.inductionOn z ?_
  intro s
  exact congrArg classOf (mulPoly_addPoly_left p q s)

def scalar (a : R) : TensorQuot R Letter :=
  classOf (singleton a ([] : Word Letter))

def generator (a : Letter) : TensorQuot R Letter :=
  classOf (singleton 1 [a])

theorem scalar_zero : scalar (Letter := Letter) (0 : R) = 0 := by
  apply classOf_eq
  intro w
  change (if ([] : Word Letter) = w then (0 : R) else 0) + 0 = 0
  split <;> exact CoeffRing.add_zero 0

theorem scalar_one : scalar (Letter := Letter) (1 : R) = 1 := rfl

theorem scalar_add (a b : R) :
    scalar (Letter := Letter) (a + b) = scalar a + scalar b := by
  apply classOf_eq
  intro w
  change
    (if ([] : Word Letter) = w then a + b else 0) + 0 =
      (if ([] : Word Letter) = w then a else 0) +
        ((if ([] : Word Letter) = w then b else 0) + 0)
  by_cases h : ([] : Word Letter) = w
  · rw [if_pos h, if_pos h, if_pos h, CoeffRing.add_zero,
      CoeffRing.add_zero]
  · rw [if_neg h, if_neg h, if_neg h, CoeffRing.add_zero,
      CoeffRing.zero_add]

theorem scalar_neg (a : R) :
    scalar (Letter := Letter) (-a) = -scalar a := by
  rfl

theorem scalar_mul (a b : R) :
    scalar (Letter := Letter) (a * b) = scalar a * scalar b := by
  exact (congrArg classOf
    (mulPoly_singletons a b ([] : Word Letter) [])).symm

theorem polyEq_scalar_central_raw (a : R) (p : Poly R Letter) :
    PolyEq
      (mulPoly (singleton a ([] : Word Letter)) p)
      (mulPoly p (singleton a ([] : Word Letter))) := by
  induction p with
  | nil =>
      intro w
      rfl
  | cons term rest ih =>
      intro w
      change coeff
          (mulPoly (singleton a [])
            (addPoly (singleton term.scalar term.word) rest)) w =
        coeff
          (mulPoly (addPoly (singleton term.scalar term.word) rest)
            (singleton a [])) w
      rw [coeff_mulPoly_addPoly_right, mulPoly_addPoly_left,
        coeff_addPoly]
      have hsingle :
          mulPoly (singleton a ([] : Word Letter))
              (singleton term.scalar term.word) =
            mulPoly (singleton term.scalar term.word)
              (singleton a []) := by
        rw [mulPoly_singletons, mulPoly_singletons, List.nil_append,
          List.append_nil, CoeffRing.mul_comm]
      rw [hsingle, ih w]

theorem scalar_central (a : R) (x : TensorQuot R Letter) :
    scalar (Letter := Letter) a * x = x * scalar a := by
  refine Quotient.inductionOn x ?_
  intro p
  apply classOf_eq
  exact polyEq_scalar_central_raw a p

end QuotientAlgebra

/-! ## Explicit target algebras and coefficientwise evaluation -/

/-- A deliberately explicit unital, possibly noncommutative algebra over
`R`.  The scalar image is central.  This is a structure parameter, not a
project axiom and not a claim that Lean Core provides Mathlib's `Algebra`
hierarchy.  A few standard consequences are listed as fields to keep the
Mathlib-free proof surface small and fully explicit. -/
structure NCAlgebra (R A : Type) [CoeffRing R] where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_right_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b)
  neg_mul : ∀ a b, neg (mul a b) = mul (neg a) b
  scalar : R → A
  scalar_zero : scalar 0 = zero
  scalar_one : scalar 1 = one
  scalar_add : ∀ a b, scalar (a + b) = add (scalar a) (scalar b)
  scalar_neg : ∀ a, scalar (-a) = neg (scalar a)
  scalar_mul : ∀ a b, scalar (a * b) = mul (scalar a) (scalar b)
  scalar_central : ∀ r a, mul (scalar r) a = mul a (scalar r)

namespace NCAlgebra

variable {R A : Type} [CoeffRing R]

theorem add_left_comm (T : NCAlgebra R A) (a b c : A) :
    T.add a (T.add b c) = T.add b (T.add a c) := by
  rw [← T.add_assoc, T.add_comm a b, T.add_assoc]

theorem eq_of_add_neg_eq_zero (T : NCAlgebra R A) {a b : A}
    (h : T.add a (T.neg b) = T.zero) : a = b := by
  calc
    a = T.add a T.zero := (T.add_zero a).symm
    _ = T.add a (T.add (T.neg b) b) := by rw [T.add_left_neg]
    _ = T.add (T.add a (T.neg b)) b := (T.add_assoc _ _ _).symm
    _ = T.add T.zero b := by rw [h]
    _ = b := T.zero_add b

end NCAlgebra

section LinearEvaluation

variable {R A Letter : Type} [CoeffRing R] [DecidableEq Letter]

def linearEval (T : NCAlgebra R A) (weight : Word Letter → A) :
    Poly R Letter → A
  | [] => T.zero
  | term :: rest =>
      T.add (T.mul (T.scalar term.scalar) (weight term.word))
        (linearEval T weight rest)

def withoutWord (w : Word Letter) : Poly R Letter → Poly R Letter
  | [] => []
  | term :: rest =>
      if term.word = w then withoutWord w rest
      else term :: withoutWord w rest

theorem withoutWord_length_le (w : Word Letter) (p : Poly R Letter) :
    (withoutWord w p).length ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl 0
  | cons term rest ih =>
      by_cases h : term.word = w
      · rw [withoutWord, if_pos h]
        exact Nat.le_succ_of_le ih
      · rw [withoutWord, if_neg h, List.length_cons, List.length_cons]
        exact Nat.succ_le_succ ih

theorem coeff_withoutWord_same (w : Word Letter) (p : Poly R Letter) :
    coeff (withoutWord w p) w = 0 := by
  induction p with
  | nil => rfl
  | cons term rest ih =>
      by_cases h : term.word = w
      · rw [withoutWord, if_pos h]
        exact ih
      · rw [withoutWord, if_neg h, coeff, if_neg h, ih,
          CoeffRing.zero_add]

theorem coeff_withoutWord_other (w out : Word Letter) (hwo : w ≠ out)
    (p : Poly R Letter) :
    coeff (withoutWord w p) out = coeff p out := by
  induction p with
  | nil => rfl
  | cons term rest ih =>
      by_cases h : term.word = w
      · rw [withoutWord, if_pos h, coeff]
        have hne : term.word ≠ out := by
          intro heq
          exact hwo (h.symm.trans heq)
        rw [if_neg hne, CoeffRing.zero_add, ih]
      · rw [withoutWord, if_neg h, coeff, coeff, ih]

theorem polyZero_withoutWord (w : Word Letter) {p : Poly R Letter}
    (hp : polyZero p) : polyZero (withoutWord w p) := by
  intro out
  by_cases h : w = out
  · subst out
    exact coeff_withoutWord_same w p
  · rw [coeff_withoutWord_other w out h, hp out]

/-- Extract all occurrences of one word from a sparse list.  This is the
finite-support lemma that makes coefficientwise quotient evaluation valid;
it is not a raw-list equality claim. -/
theorem linearEval_extract_word (T : NCAlgebra R A)
    (weight : Word Letter → A) (w : Word Letter) (p : Poly R Letter) :
    linearEval T weight p =
      T.add (T.mul (T.scalar (coeff p w)) (weight w))
        (linearEval T weight (withoutWord w p)) := by
  induction p with
  | nil =>
      change T.zero =
        T.add (T.mul (T.scalar 0) (weight w)) T.zero
      rw [T.scalar_zero, T.zero_mul, T.zero_add]
  | cons term rest ih =>
      by_cases h : term.word = w
      · subst w
        simp only [linearEval, coeff, withoutWord]
        change
          T.add (T.mul (T.scalar term.scalar) (weight term.word))
              (linearEval T weight rest) =
            T.add
              (T.mul
                (T.scalar (term.scalar + coeff rest term.word))
                (weight term.word))
              (linearEval T weight (withoutWord term.word rest))
        rw [ih, T.scalar_add, T.right_distrib]
        exact (T.add_assoc _ _ _).symm
      · simp only [linearEval, coeff, withoutWord, if_neg h]
        change
          T.add (T.mul (T.scalar term.scalar) (weight term.word))
              (linearEval T weight rest) =
            T.add
              (T.mul
                (T.scalar (0 + coeff rest w)) (weight w))
              (T.add (T.mul (T.scalar term.scalar) (weight term.word))
                (linearEval T weight (withoutWord w rest)))
        rw [CoeffRing.zero_add, ih]
        exact NCAlgebra.add_left_comm T _ _ _

/-- A coefficientwise-zero sparse polynomial evaluates to zero for every
weight function into every explicit target algebra. -/
theorem linearEval_zero_of_polyZero (T : NCAlgebra R A)
    (weight : Word Letter → A) (p : Poly R Letter) (hp : polyZero p) :
    linearEval T weight p = T.zero := by
  let motive : Nat → Prop := fun n =>
    ∀ q : Poly R Letter, q.length = n → polyZero q →
      linearEval T weight q = T.zero
  refine Nat.strongRecOn (motive := motive) p.length ?_ p rfl hp
  intro n ih q hlength hq
  cases q with
  | nil => rfl
  | cons term rest =>
      have hshort :
          (withoutWord term.word (term :: rest)).length < n := by
        have hle := withoutWord_length_le term.word rest
        have hlt :
            (withoutWord term.word (term :: rest)).length <
              (term :: rest).length := by
          rw [withoutWord, if_pos rfl]
          exact Nat.lt_succ_of_le hle
        rw [← hlength]
        exact hlt
      have hremoved :
          polyZero (withoutWord term.word (term :: rest)) :=
        polyZero_withoutWord term.word hq
      have hrec := ih _ hshort
        (withoutWord term.word (term :: rest)) rfl hremoved
      rw [linearEval_extract_word T weight term.word (term :: rest),
        hq term.word, T.scalar_zero, T.zero_mul, hrec, T.zero_add]

theorem linearEval_addPoly (T : NCAlgebra R A)
    (weight : Word Letter → A) (p q : Poly R Letter) :
    linearEval T weight (addPoly p q) =
      T.add (linearEval T weight p) (linearEval T weight q) := by
  induction p with
  | nil =>
      exact (T.zero_add _).symm
  | cons term rest ih =>
      change
        T.add (T.mul (T.scalar term.scalar) (weight term.word))
            (linearEval T weight (addPoly rest q)) =
          T.add
            (T.add (T.mul (T.scalar term.scalar) (weight term.word))
              (linearEval T weight rest))
            (linearEval T weight q)
      rw [ih, T.add_assoc]

theorem linearEval_signedPoly_true (T : NCAlgebra R A)
    (weight : Word Letter → A) (p : Poly R Letter) :
    linearEval T weight (signedPoly true p) =
      T.neg (linearEval T weight p) := by
  induction p with
  | nil =>
      have h := T.add_left_neg T.zero
      rw [T.add_zero] at h
      exact h.symm
  | cons term rest ih =>
      change
        T.add
            (T.mul (T.scalar (-term.scalar)) (weight term.word))
            (linearEval T weight (signedPoly true rest)) =
          T.neg
            (T.add (T.mul (T.scalar term.scalar) (weight term.word))
              (linearEval T weight rest))
      rw [T.scalar_neg, ← T.neg_mul, ih, T.neg_add]

theorem linearEval_respects_polyEq (T : NCAlgebra R A)
    (weight : Word Letter → A) {p q : Poly R Letter} (h : PolyEq p q) :
    linearEval T weight p = linearEval T weight q := by
  have hzero := polyZero_difference_of_polyEq h
  have heval := linearEval_zero_of_polyZero T weight
    (addPoly p (signedPoly true q)) hzero
  rw [linearEval_addPoly, linearEval_signedPoly_true] at heval
  exact NCAlgebra.eq_of_add_neg_eq_zero T heval

def quotientLinearEval (T : NCAlgebra R A) (weight : Word Letter → A)
    (x : TensorQuot R Letter) : A :=
  Quotient.liftOn x (linearEval T weight)
    (fun _ _ h => linearEval_respects_polyEq T weight h)

@[simp] theorem quotientLinearEval_classOf (T : NCAlgebra R A)
    (weight : Word Letter → A) (p : Poly R Letter) :
    quotientLinearEval T weight (classOf p) = linearEval T weight p := rfl

end LinearEvaluation

/-! ## Free noncommutative algebra universal property -/

section UniversalProperty

variable {R A Letter : Type} [CoeffRing R] [DecidableEq Letter]

def wordEval (T : NCAlgebra R A) (gen : Letter → A) : Word Letter → A
  | [] => T.one
  | a :: rest => T.mul (gen a) (wordEval T gen rest)

theorem wordEval_append (T : NCAlgebra R A) (gen : Letter → A)
    (u v : Word Letter) :
    wordEval T gen (u ++ v) =
      T.mul (wordEval T gen u) (wordEval T gen v) := by
  induction u with
  | nil =>
      exact (T.one_mul _).symm
  | cons a rest ih =>
      change
        T.mul (gen a) (wordEval T gen (rest ++ v)) =
          T.mul (T.mul (gen a) (wordEval T gen rest))
            (wordEval T gen v)
      rw [ih, T.mul_assoc]

def monomialValue (T : NCAlgebra R A) (gen : Letter → A)
    (a : R) (w : Word Letter) : A :=
  T.mul (T.scalar a) (wordEval T gen w)

def polyEval (T : NCAlgebra R A) (gen : Letter → A)
    (p : Poly R Letter) : A :=
  linearEval T (wordEval T gen) p

theorem polyEval_singleton (T : NCAlgebra R A) (gen : Letter → A)
    (a : R) (w : Word Letter) :
    polyEval T gen (singleton a w) = monomialValue T gen a w := by
  change T.add (monomialValue T gen a w) T.zero = monomialValue T gen a w
  exact T.add_zero _

@[simp] theorem polyEval_cons (T : NCAlgebra R A) (gen : Letter → A)
    (term : Term R Letter) (rest : Poly R Letter) :
    polyEval T gen (term :: rest) =
      T.add (monomialValue T gen term.scalar term.word)
        (polyEval T gen rest) := rfl

theorem monomialValue_mul (T : NCAlgebra R A) (gen : Letter → A)
    (a b : R) (u v : Word Letter) :
    monomialValue T gen (a * b) (u ++ v) =
      T.mul (monomialValue T gen a u) (monomialValue T gen b v) := by
  change
    T.mul (T.scalar (a * b)) (wordEval T gen (u ++ v)) =
      T.mul
        (T.mul (T.scalar a) (wordEval T gen u))
        (T.mul (T.scalar b) (wordEval T gen v))
  rw [T.scalar_mul, wordEval_append]
  calc
    T.mul (T.mul (T.scalar a) (T.scalar b))
        (T.mul (wordEval T gen u) (wordEval T gen v)) =
      T.mul (T.scalar a)
        (T.mul (T.scalar b)
          (T.mul (wordEval T gen u) (wordEval T gen v))) :=
        T.mul_assoc _ _ _
    _ = T.mul (T.scalar a)
        (T.mul (T.mul (T.scalar b) (wordEval T gen u))
          (wordEval T gen v)) := by rw [T.mul_assoc]
    _ = T.mul (T.scalar a)
        (T.mul (T.mul (wordEval T gen u) (T.scalar b))
          (wordEval T gen v)) := by
        rw [T.scalar_central b (wordEval T gen u)]
    _ = T.mul (T.scalar a)
        (T.mul (wordEval T gen u)
          (T.mul (T.scalar b) (wordEval T gen v))) := by
        rw [T.mul_assoc]
    _ = T.mul
        (T.mul (T.scalar a) (wordEval T gen u))
        (T.mul (T.scalar b) (wordEval T gen v)) :=
        (T.mul_assoc _ _ _).symm

theorem polyEval_addPoly (T : NCAlgebra R A) (gen : Letter → A)
    (p q : Poly R Letter) :
    polyEval T gen (addPoly p q) =
      T.add (polyEval T gen p) (polyEval T gen q) :=
  linearEval_addPoly T (wordEval T gen) p q

theorem polyEval_signedPoly_true (T : NCAlgebra R A)
    (gen : Letter → A) (p : Poly R Letter) :
    polyEval T gen (signedPoly true p) = T.neg (polyEval T gen p) :=
  linearEval_signedPoly_true T (wordEval T gen) p

theorem polyEval_mulPoly_singleton_left (T : NCAlgebra R A)
    (gen : Letter → A) (a : R) (u : Word Letter)
    (q : Poly R Letter) :
    polyEval T gen (mulPoly (singleton a u) q) =
      T.mul (monomialValue T gen a u) (polyEval T gen q) := by
  induction q with
  | nil =>
      change T.zero = T.mul (monomialValue T gen a u) T.zero
      exact (T.mul_zero _).symm
  | cons term rest ih =>
      change polyEval T gen
          (mulPoly (singleton a u)
            (addPoly (singleton term.scalar term.word) rest)) = _
      rw [mulPoly_singleton_addPoly, polyEval_addPoly,
        mulPoly_singletons, polyEval_singleton, monomialValue_mul, ih]
      rw [polyEval_cons, T.left_distrib]

theorem polyEval_mulPoly (T : NCAlgebra R A) (gen : Letter → A)
    (p q : Poly R Letter) :
    polyEval T gen (mulPoly p q) =
      T.mul (polyEval T gen p) (polyEval T gen q) := by
  induction p with
  | nil =>
      change T.zero = T.mul T.zero (polyEval T gen q)
      exact (T.zero_mul _).symm
  | cons term rest ih =>
      change polyEval T gen
          (mulPoly
            (addPoly (singleton term.scalar term.word) rest) q) = _
      rw [mulPoly_addPoly_left, polyEval_addPoly,
        polyEval_mulPoly_singleton_left, ih]
      rw [polyEval_cons, T.right_distrib]

def quotientEval (T : NCAlgebra R A) (gen : Letter → A)
    (x : TensorQuot R Letter) : A :=
  quotientLinearEval T (wordEval T gen) x

@[simp] theorem quotientEval_classOf (T : NCAlgebra R A)
    (gen : Letter → A) (p : Poly R Letter) :
    quotientEval T gen (classOf p) = polyEval T gen p := rfl

theorem quotientEval_zero (T : NCAlgebra R A) (gen : Letter → A) :
    quotientEval T gen (0 : TensorQuot R Letter) = T.zero := rfl

theorem quotientEval_one (T : NCAlgebra R A) (gen : Letter → A) :
    quotientEval T gen (1 : TensorQuot R Letter) = T.one := by
  change T.add
      (T.mul (T.scalar 1) (wordEval T gen [])) T.zero = T.one
  rw [T.scalar_one, wordEval, T.mul_one, T.add_zero]

theorem quotientEval_add (T : NCAlgebra R A) (gen : Letter → A)
    (x y : TensorQuot R Letter) :
    quotientEval T gen (x + y) =
      T.add (quotientEval T gen x) (quotientEval T gen y) := by
  refine Quotient.inductionOn x ?_
  intro p
  refine Quotient.inductionOn y ?_
  intro q
  exact polyEval_addPoly T gen p q

theorem quotientEval_neg (T : NCAlgebra R A) (gen : Letter → A)
    (x : TensorQuot R Letter) :
    quotientEval T gen (-x) = T.neg (quotientEval T gen x) := by
  refine Quotient.inductionOn x ?_
  intro p
  exact polyEval_signedPoly_true T gen p

theorem quotientEval_mul (T : NCAlgebra R A) (gen : Letter → A)
    (x y : TensorQuot R Letter) :
    quotientEval T gen (x * y) =
      T.mul (quotientEval T gen x) (quotientEval T gen y) := by
  refine Quotient.inductionOn x ?_
  intro p
  refine Quotient.inductionOn y ?_
  intro q
  exact polyEval_mulPoly T gen p q

theorem quotientEval_scalar (T : NCAlgebra R A) (gen : Letter → A)
    (a : R) :
    quotientEval T gen (scalar (Letter := Letter) a) = T.scalar a := by
  change T.add
      (T.mul (T.scalar a) (wordEval T gen [])) T.zero = T.scalar a
  rw [wordEval, T.mul_one, T.add_zero]

theorem quotientEval_generator (T : NCAlgebra R A) (gen : Letter → A)
    (a : Letter) : quotientEval T gen (generator a) = gen a := by
  change T.add
      (T.mul (T.scalar 1) (T.mul (gen a) T.one)) T.zero = gen a
  rw [T.scalar_one, T.one_mul, T.mul_one, T.add_zero]

/-- Morphisms from the coefficient quotient into an explicit target
algebra.  All preservation laws are fields, so the theorem's hypotheses are
mechanically visible without importing a hidden typeclass hierarchy. -/
structure TensorHom (T : NCAlgebra R A) where
  toFun : TensorQuot R Letter → A
  map_zero : toFun 0 = T.zero
  map_one : toFun 1 = T.one
  map_add : ∀ x y, toFun (x + y) = T.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (-x) = T.neg (toFun x)
  map_mul : ∀ x y, toFun (x * y) = T.mul (toFun x) (toFun y)
  map_scalar : ∀ r, toFun (scalar (Letter := Letter) r) = T.scalar r

def canonicalTensorHom (T : NCAlgebra R A) (gen : Letter → A) :
    TensorHom (Letter := Letter) T where
  toFun := quotientEval T gen
  map_zero := quotientEval_zero T gen
  map_one := quotientEval_one T gen
  map_add := quotientEval_add T gen
  map_neg := quotientEval_neg T gen
  map_mul := quotientEval_mul T gen
  map_scalar := quotientEval_scalar T gen

def wordClass : Word Letter → TensorQuot R Letter
  | [] => 1
  | a :: rest => generator a * wordClass rest

theorem wordClass_eq_classOf (w : Word Letter) :
    wordClass (R := R) w = classOf (singleton 1 w) := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
      rw [wordClass, ih]
      change classOf (mulPoly (singleton 1 [a]) (singleton 1 rest)) = _
      rw [mulPoly_singletons, CoeffRing.one_mul]
      rfl

theorem classOf_cons (term : Term R Letter) (rest : Poly R Letter) :
    classOf (term :: rest) =
      scalar term.scalar * wordClass term.word + classOf rest := by
  rw [wordClass_eq_classOf]
  change classOf (term :: rest) =
    classOf (mulPoly (singleton term.scalar []) (singleton 1 term.word)) +
      classOf rest
  rw [mulPoly_singletons, CoeffRing.mul_one, List.nil_append]
  rfl

theorem TensorHom.map_wordClass (T : NCAlgebra R A) (gen : Letter → A)
    (F : TensorHom (Letter := Letter) T)
    (hgen : ∀ a, F.toFun (generator a) = gen a)
    (w : Word Letter) :
    F.toFun (wordClass w) = wordEval T gen w := by
  induction w with
  | nil => exact F.map_one
  | cons a rest ih =>
      rw [wordClass, F.map_mul, hgen a, ih]
      rfl

theorem TensorHom.eq_canonical_on_classOf
    (T : NCAlgebra R A) (gen : Letter → A)
    (F : TensorHom (Letter := Letter) T)
    (hgen : ∀ a, F.toFun (generator a) = gen a)
    (p : Poly R Letter) :
    F.toFun (classOf p) = quotientEval T gen (classOf p) := by
  induction p with
  | nil => exact F.map_zero
  | cons term rest ih =>
      calc
        F.toFun (classOf (term :: rest)) =
            F.toFun
              (scalar term.scalar * wordClass term.word + classOf rest) :=
          congrArg F.toFun (classOf_cons term rest)
        _ = T.add
            (T.mul (T.scalar term.scalar) (wordEval T gen term.word))
            (F.toFun (classOf rest)) := by
          rw [F.map_add, F.map_mul, F.map_scalar,
            F.map_wordClass T gen hgen]
        _ = T.add
            (T.mul (T.scalar term.scalar) (wordEval T gen term.word))
            (quotientEval T gen (classOf rest)) := by rw [ih]
        _ = quotientEval T gen (classOf (term :: rest)) := rfl

theorem TensorHom.eq_canonical
    (T : NCAlgebra R A) (gen : Letter → A)
    (F : TensorHom (Letter := Letter) T)
    (hgen : ∀ a, F.toFun (generator a) = gen a)
    (x : TensorQuot R Letter) :
    F.toFun x = quotientEval T gen x := by
  refine Quotient.inductionOn x ?_
  intro p
  exact F.eq_canonical_on_classOf T gen hgen p

theorem TensorHom.ext {T : NCAlgebra R A}
    {F G : TensorHom (Letter := Letter) T}
    (h : ∀ x, F.toFun x = G.toFun x) : F = G := by
  cases F with
  | mk f fzero fone fadd fneg fmul fscalar =>
      cases G with
      | mk g gzero gone gadd gneg gmul gscalar =>
          have hfg : f = g := funext h
          subst g
          rfl

/-- Categorical universal property in the explicit Mathlib-free interface:
for every target algebra and every generator map, there is a unique
unital, additive, multiplicative, scalar-preserving map extending it. -/
theorem tensorQuot_universal_property (T : NCAlgebra R A)
    (gen : Letter → A) :
    ∃ F : TensorHom (Letter := Letter) T,
      (∀ a, F.toFun (generator a) = gen a) ∧
      ∀ G : TensorHom (Letter := Letter) T,
        (∀ a, G.toFun (generator a) = gen a) → G = F := by
  refine ⟨canonicalTensorHom T gen, quotientEval_generator T gen, ?_⟩
  intro G hgen
  apply TensorHom.ext
  intro x
  exact G.eq_canonical T gen hgen x

end UniversalProperty

/-! ## Descent of the frozen odd derivation -/

section QuotientDerivation

variable {R Letter : Type} [CoeffRing R] [DecidableEq Letter]

def coeffRingNCAlgebra : NCAlgebra R R where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  add_assoc := CoeffRing.add_assoc
  add_comm := CoeffRing.add_comm
  zero_add := CoeffRing.zero_add
  add_zero := CoeffRing.add_zero
  add_left_neg := CoeffRing.add_left_neg
  add_right_neg := CoeffRing.add_right_neg
  mul_assoc := CoeffRing.mul_assoc
  one_mul := CoeffRing.one_mul
  mul_one := CoeffRing.mul_one
  zero_mul := CoeffRing.zero_mul
  mul_zero := CoeffRing.mul_zero
  left_distrib := CoeffRing.left_distrib
  right_distrib := CoeffRing.right_distrib
  neg_add := CoeffRing.neg_add
  neg_mul := CoeffRing.neg_mul
  scalar := fun a => a
  scalar_zero := rfl
  scalar_one := rfl
  scalar_add := fun _ _ => rfl
  scalar_neg := fun _ => rfl
  scalar_mul := fun _ _ => rfl
  scalar_central := CoeffRing.mul_comm

theorem coeff_dPoly_eq_linearEval (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (p : Poly R Letter)
    (out : Word Letter) :
    coeff (dPoly parity delta p) out =
      linearEval (coeffRingNCAlgebra (R := R))
        (fun w => coeff (dWord parity delta w) out) p := by
  induction p with
  | nil => rfl
  | cons term rest ih =>
      rw [dPoly_cons, coeff_addPoly, coeff_scalePoly, ih]
      rfl

theorem dPoly_respects_polyEq (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) {p q : Poly R Letter}
    (h : PolyEq p q) : PolyEq (dPoly parity delta p) (dPoly parity delta q) := by
  intro out
  rw [coeff_dPoly_eq_linearEval, coeff_dPoly_eq_linearEval]
  exact linearEval_respects_polyEq (coeffRingNCAlgebra (R := R))
    (fun w => coeff (dWord parity delta w) out) h

def quotientD (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (x : TensorQuot R Letter) :
    TensorQuot R Letter :=
  Quotient.liftOn x
    (fun p => classOf (dPoly parity delta p))
    (fun _ _ h => classOf_eq (dPoly_respects_polyEq parity delta h))

@[simp] theorem quotientD_classOf (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (p : Poly R Letter) :
    quotientD parity delta (classOf p) = classOf (dPoly parity delta p) := rfl

theorem quotientD_zero (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) :
    quotientD parity delta (0 : TensorQuot R Letter) = 0 := rfl

theorem quotientD_add (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (x y : TensorQuot R Letter) :
    quotientD parity delta (x + y) =
      quotientD parity delta x + quotientD parity delta y := by
  refine Quotient.inductionOn x ?_
  intro p
  refine Quotient.inductionOn y ?_
  intro q
  exact congrArg classOf (dPoly_addPoly parity delta p q)

theorem quotientD_scalar (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (a : R)
    (x : TensorQuot R Letter) :
    quotientD parity delta (scalar (Letter := Letter) a * x) =
      scalar a * quotientD parity delta x := by
  refine Quotient.inductionOn x ?_
  intro p
  change classOf
      (dPoly parity delta
        (mulPoly (singleton a []) p)) =
    classOf (mulPoly (singleton a []) (dPoly parity delta p))
  have hscale : mulPoly (singleton a ([] : Word Letter)) p =
      scalePoly a p := by
    rw [singleton_eq_scalePoly_singleton_one,
      ← scalePoly_mulPoly_left, mulPoly_one_left]
  rw [hscale, dPoly_scalePoly]
  have hscale' : mulPoly (singleton a ([] : Word Letter))
      (dPoly parity delta p) = scalePoly a (dPoly parity delta p) := by
    rw [singleton_eq_scalePoly_singleton_one,
      ← scalePoly_mulPoly_left, mulPoly_one_left]
  rw [hscale']

theorem coeff_twistPoly (parity : Letter → Bool) (p : Poly R Letter)
    (out : Word Letter) :
    coeff (twistPoly parity p) out =
      signed (wordParity parity out) (coeff p out) := by
  induction p with
  | nil =>
      exact (signed_zero (R := R) (wordParity parity out)).symm
  | cons term rest ih =>
      change
        (if term.word = out then
            signed (wordParity parity term.word) term.scalar else 0) +
            coeff (twistPoly parity rest) out =
          signed (wordParity parity out)
            ((if term.word = out then term.scalar else 0) + coeff rest out)
      rw [ih, signed_add]
      by_cases h : term.word = out
      · subst out
        simp
      · simp only [if_neg h, signed_zero]

theorem twistPoly_respects_polyEq (parity : Letter → Bool)
    {p q : Poly R Letter} (h : PolyEq p q) :
    PolyEq (twistPoly parity p) (twistPoly parity q) := by
  intro out
  rw [coeff_twistPoly, coeff_twistPoly, h out]

def quotientTwist (parity : Letter → Bool) (x : TensorQuot R Letter) :
    TensorQuot R Letter :=
  Quotient.liftOn x
    (fun p => classOf (twistPoly parity p))
    (fun _ _ h => classOf_eq (twistPoly_respects_polyEq parity h))

@[simp] theorem quotientTwist_classOf (parity : Letter → Bool)
    (p : Poly R Letter) :
    quotientTwist parity (classOf p) = classOf (twistPoly parity p) := rfl

theorem quotientD_leibniz (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (x y : TensorQuot R Letter) :
    quotientD parity delta (x * y) =
      quotientD parity delta x * y +
        quotientTwist parity x * quotientD parity delta y := by
  refine Quotient.inductionOn x ?_
  intro p
  refine Quotient.inductionOn y ?_
  intro q
  apply classOf_eq
  intro out
  rw [coeff_addPoly]
  exact coeff_dPoly_mulPoly parity delta p q out

theorem quotientD_generator (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) (a : Letter) :
    quotientD parity delta (generator a) = classOf (delta a) := by
  change classOf (dPoly parity delta (singleton 1 [a])) = classOf (delta a)
  rw [dPoly_singleton, dWord_singleton, scalePoly_one]

theorem classOf_eq_zero_iff (p : Poly R Letter) :
    classOf p = (0 : TensorQuot R Letter) ↔ polyZero p := by
  constructor
  · intro h
    have heq : PolyEq p ([] : Poly R Letter) := by
      change
        Quotient.mk (coefficientSetoid (R := R) (Letter := Letter)) p =
          Quotient.mk (coefficientSetoid (R := R) (Letter := Letter)) [] at h
      exact Quotient.exact h
    intro w
    exact heq w
  · intro hp
    apply classOf_eq
    intro w
    exact hp w

def QuotientSquareZeroOnGenerators (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) : Prop :=
  ∀ a : Letter,
    quotientD parity delta (quotientD parity delta (generator a)) = 0

theorem quotientSquareZeroOnGenerators_iff (parity : Letter → Bool)
    (delta : Letter → Poly R Letter) :
    QuotientSquareZeroOnGenerators parity delta ↔
      SquareZeroOnGenerators parity delta := by
  constructor
  · intro h a
    have ha := h a
    rw [quotientD_generator] at ha
    exact (classOf_eq_zero_iff (dPoly parity delta (delta a))).mp ha
  · intro h a
    rw [quotientD_generator]
    exact (classOf_eq_zero_iff (dPoly parity delta (delta a))).mpr (h a)

/-- The frozen raw sparse square-zero theorem descends to the coefficient
quotient.  The hypothesis is stated intrinsically on quotient generators
and converted back by `Quotient.exact`; no representative equality is
silently assumed. -/
theorem quotientD_square_zero_of_generators (parity : Letter → Bool)
    (delta : Letter → Poly R Letter)
    (hOdd : OddGeneratorMap parity delta)
    (hGenerators : QuotientSquareZeroOnGenerators parity delta)
    (x : TensorQuot R Letter) :
    quotientD parity delta (quotientD parity delta x) = 0 := by
  have hRaw : SquareZeroOnGenerators parity delta :=
    (quotientSquareZeroOnGenerators_iff parity delta).mp hGenerators
  refine Quotient.inductionOn x ?_
  intro p
  apply (classOf_eq_zero_iff
    (dPoly parity delta (dPoly parity delta p))).mpr
  exact d2Poly_zero_of_squareZeroOnGenerators parity delta hOdd hRaw p

end QuotientDerivation

end CodexAIGC.TensorQuotient
