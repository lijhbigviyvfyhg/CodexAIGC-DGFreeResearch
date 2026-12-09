import «CodexAIGC.KoszulSparseDerivation»

/-!
Independent import client for the generic Koszul sparse derivation theorem.
It intentionally proves a tiny concrete instantiation only after importing
the compiled atomic module; the substantive results remain the generic
theorems in that module.
-/

open CodexAIGC.KoszulSparseDerivation

#check natParity
#check dWord_append
#check coeff_dPoly_mulPoly
#check coeff_d2Word_append
#check d2Word_zero_of_squareZeroOnGenerators
#check d2Poly_zero_of_squareZeroOnGenerators

#print axioms dWord_append
#print axioms coeff_dPoly_mulPoly
#print axioms coeff_d2Word_append
#print axioms d2Poly_zero_of_squareZeroOnGenerators

namespace CodexAIGC.KoszulSparseDerivationAudit

instance unitCoeffRing : CoeffRing Unit where
  zero := ()
  one := ()
  add := fun _ _ => ()
  mul := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := by intros; rfl
  add_comm := by intros; rfl
  zero_add := by intros; rfl
  add_zero := by intros; rfl
  add_left_neg := by intros; rfl
  add_right_neg := by intros; rfl
  mul_assoc := by intros; rfl
  mul_comm := by intros; rfl
  one_mul := by intros; rfl
  mul_one := by intros; rfl
  zero_mul := by intros; rfl
  mul_zero := by intros; rfl
  left_distrib := by intros; rfl
  right_distrib := by intros; rfl
  neg_neg := by intros; rfl
  neg_add := by intros; rfl
  neg_mul := by intros; rfl
  mul_neg := by intros; rfl

def emptyDelta (_ : Bool) : Poly Unit Bool := []

theorem emptyDelta_odd : OddGeneratorMap (fun b : Bool => b) emptyDelta := by
  intro a term h
  exact False.elim (List.not_mem_nil h)

theorem emptyDelta_squareZero :
    SquareZeroOnGenerators (fun b : Bool => b) emptyDelta := by
  intro a out
  rfl

theorem imported_generic_theorem_smoke (q : Poly Unit Bool) :
    polyZero
      (dPoly (fun b : Bool => b) emptyDelta
        (dPoly (fun b : Bool => b) emptyDelta q)) :=
  d2Poly_zero_of_squareZeroOnGenerators
    (fun b : Bool => b) emptyDelta emptyDelta_odd emptyDelta_squareZero q

end CodexAIGC.KoszulSparseDerivationAudit
