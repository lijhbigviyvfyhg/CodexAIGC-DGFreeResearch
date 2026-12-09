import MaoLuKoszulBidual.OppositeOperators
import MaoLuDual.RegularVectorHom

namespace MaoLuKoszulBidual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def strictDoubleHomModule (M : Bimod A B) (N : LeftModule A) : LeftModule A :=
  (restrictScalars (oppositeInvolution A).inv).obj
    (homOpGradedAction (oppositeBimodule M) (homOpGradedAction M N).toModule).toModule

def bidualValueCochain (M : Bimod A B) (N : LeftModule A) (r : ℤ) (x : N.X.X r) :
    Cochain (moduleHomComplex N (leftUnderlying M)) M.X r :=
  Cochain.mk fun j q h => ModuleCat.ofHom {
    toFun z := (r*j).negOnePow • z.val.v r q (by omega) x
    map_add' z w := by
      simp only [Submodule.coe_add,Cochain.add_v,ModuleCat.hom_add,LinearMap.add_apply,smul_add]
    map_smul' c z := by
      simp only [SetLike.val_smul,Cochain.smul_v,ModuleCat.hom_smul,LinearMap.smul_apply]
      exact smul_comm _ _ _ }

theorem bidualValueCochain_linear (M : Bimod A B) (N : LeftModule A)
    (r : ℤ) (x : N.X.X r) :
    IsALinear (M := (homOpGradedAction M N).toModule)
      (N := leftUnderlying (oppositeBimodule M)) (bidualValueCochain M N r x) := by
  apply (isALinear_iff_components _).2
  intro i j q h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b z
  simp only [GradedAction.actionComponent_toModule]
  change (r*(i+j)).negOnePow •
      (moduleCochainComp z (rightModuleOperator M i b) (by omega)).val.v r q (by omega) x =
    (r*i).negOnePow • homogeneousAction (rightAsLeft M) i (j+r) q (by omega) b
      ((r*j).negOnePow • z.val.v r (j+r) (by omega) x)
  rw [homogeneousAction_units_right,smul_smul,← Int.negOnePow_add]
  have hs : r*(i+j)=r*i+r*j := by ring
  rw [hs]
  congr 1
  change (z.val.comp (rightModuleOperator M i b).val (by omega)).v r q (by omega) x = _
  rw [Cochain.comp_v _ _ (by omega) r (j+r) q (by omega) (by omega)]
  rfl

def bidualValue (M : Bimod A B) (N : LeftModule A) (r : ℤ) (x : N.X.X r) :
    aLinearCochains (homOpGradedAction M N).toModule
      (leftUnderlying (oppositeBimodule M)) r :=
  ⟨bidualValueCochain M N r x,bidualValueCochain_linear M N r x⟩

end
end MaoLuKoszulBidual
