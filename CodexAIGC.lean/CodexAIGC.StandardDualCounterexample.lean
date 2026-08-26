/-!
Finite Lean 4 certificate for the standard-graded counterexample used in the
DG-free-algebra audit.

Over F₂, take the comultiplication

  Δ(x) = x ⊗ x,    Δ(y) = x ⊗ y.

The coefficient-level theorem `delta_coassociative` checks coassociativity.
The finite dual has multiplication

  (a,b) * (c,d) = (ac,ad),

so eₓe_y=e_y but e_yeₓ=0.  Thus the dual algebra is associative and
noncommutative.  This file intentionally certifies this counterexample only;
it is not a formalization of the general classification theorem.
-/

namespace CodexAIGC.StandardDualCounterexample

inductive Basis where
  | x
  | y
deriving DecidableEq, Repr

open Basis

/-- The coefficient of `left ⊗ right` in Δ(source). -/
def deltaCoeff : Basis → Basis → Basis → Bool
  | x, x, x => true
  | y, x, y => true
  | _, _, _ => false

/-- Coefficient of `a ⊗ b ⊗ c` in `(Δ ⊗ id) Δ(v)`. -/
def leftTripleCoeff (v a b c : Basis) : Bool :=
  Bool.xor
    (deltaCoeff v x c && deltaCoeff x a b)
    (deltaCoeff v y c && deltaCoeff y a b)

/-- Coefficient of `a ⊗ b ⊗ c` in `(id ⊗ Δ) Δ(v)`. -/
def rightTripleCoeff (v a b c : Basis) : Bool :=
  Bool.xor
    (deltaCoeff v a x && deltaCoeff x b c)
    (deltaCoeff v a y && deltaCoeff y b c)

/-- Δ is coassociative, checked on every coefficient in the basis. -/
theorem delta_coassociative (v a b c : Basis) :
    leftTripleCoeff v a b c = rightTripleCoeff v a b c := by
  cases v <;> cases a <;> cases b <;> cases c <;> decide

/-- A vector of the two values of a functional on x and y. -/
structure DualVec where
  atX : Bool
  atY : Bool
deriving DecidableEq, Repr

/-- Addition in the two-dimensional F₂ vector space. -/
def add (p q : DualVec) : DualVec :=
  ⟨Bool.xor p.atX q.atX, Bool.xor p.atY q.atY⟩

def zero : DualVec := ⟨false, false⟩
def ex : DualVec := ⟨true, false⟩
def ey : DualVec := ⟨false, true⟩

/-- Multiplication dual to `deltaCoeff`. -/
def mul (p q : DualVec) : DualVec :=
  ⟨p.atX && q.atX, p.atX && q.atY⟩

theorem add_assoc (p q r : DualVec) :
    add (add p q) r = add p (add q r) := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  rcases r with ⟨r₁, r₂⟩
  cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
    cases r₁ <;> cases r₂ <;> rfl

theorem add_zero (p : DualVec) : add p zero = p := by
  rcases p with ⟨p₁, p₂⟩
  cases p₁ <;> cases p₂ <;> rfl

theorem zero_add (p : DualVec) : add zero p = p := by
  rcases p with ⟨p₁, p₂⟩
  cases p₁ <;> cases p₂ <;> rfl

theorem add_self (p : DualVec) : add p p = zero := by
  rcases p with ⟨p₁, p₂⟩
  cases p₁ <;> cases p₂ <;> rfl

/-- The multiplication dual to Δ is associative. -/
theorem mul_assoc (p q r : DualVec) :
    mul (mul p q) r = mul p (mul q r) := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  rcases r with ⟨r₁, r₂⟩
  cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
    cases r₁ <;> cases r₂ <;> rfl

theorem left_distributive (p q r : DualVec) :
    mul p (add q r) = add (mul p q) (mul p r) := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  rcases r with ⟨r₁, r₂⟩
  cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
    cases r₁ <;> cases r₂ <;> rfl

theorem right_distributive (p q r : DualVec) :
    mul (add p q) r = add (mul p r) (mul q r) := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  rcases r with ⟨r₁, r₂⟩
  cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
    cases r₁ <;> cases r₂ <;> rfl

theorem ex_mul_ey : mul ex ey = ey := by rfl
theorem ey_mul_ex : mul ey ex = zero := by rfl

/-- The finite dual is not commutative. -/
theorem dual_not_commutative : mul ex ey ≠ mul ey ex := by decide

end CodexAIGC.StandardDualCounterexample
