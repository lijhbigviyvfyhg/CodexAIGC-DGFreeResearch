import MaoLuKoszulBidual.HomComparisonValues

namespace MaoLuKoszulBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {B : DGAlgebra.Algebra R}

theorem leftRight_actionCochain (P : LeftModule (opposite B)) (i : ℤ) (b : B.X.X i) :
    actionCochain (rightAsLeft (leftAsRight P)) i b = actionCochain P i b := by
  apply Cochain.ext
  intro j q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (actionMap (rightAsLeft (leftAsRight P))).f q
      (tmul B.X P.X i j q (by omega) b x) =
    (actionMap P).f q (tmul B.X P.X i j q (by omega) b x)
  rw [leftRight_action]
  rfl

theorem leftRightEnd_linear_iff (P : LeftModule (opposite B)) {r : ℤ}
    (f : Cochain P.X P.X r) :
    IsALinear (M := rightAsLeft (leftAsRight P)) (N := rightAsLeft (leftAsRight P)) f ↔
      IsALinear (M := P) (N := P) f := by
  constructor
  · intro hf i t h b
    have he := hf i t h b
    rw [leftRight_actionCochain P i b] at he
    exact he
  · intro hf i t h b
    rw [leftRight_actionCochain P i b]
    exact hf i t h b

def leftRightEndLinearEquiv (P : LeftModule (opposite B)) (r : ℤ) :
    aLinearCochains P P r ≃ₗ[R]
      aLinearCochains (rightAsLeft (leftAsRight P)) (rightAsLeft (leftAsRight P)) r where
  toFun f := ⟨f.val,(leftRightEnd_linear_iff P f.val).2 f.property⟩
  invFun f := ⟨f.val,(leftRightEnd_linear_iff P f.val).1 f.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def leftRightEndComplexIso (P : LeftModule (opposite B)) :
    moduleHomComplex P P ≅
      moduleHomComplex (rightAsLeft (leftAsRight P)) (rightAsLeft (leftAsRight P)) :=
  HomologicalComplex.Hom.isoOfComponents (fun r => (leftRightEndLinearEquiv P r).toModuleIso) (by
    intro i j h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl)

theorem leftRightEndComplexIso_val (P : LeftModule (opposite B))
    (r : ℤ) (f : aLinearCochains P P r) :
    ((leftRightEndComplexIso P).hom.f r f).val = f.val := rfl

end
end MaoLuKoszulBidual
