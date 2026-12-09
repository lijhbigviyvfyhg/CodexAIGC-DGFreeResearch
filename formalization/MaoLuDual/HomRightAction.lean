import MaoLuDual.RightOperators
import DGAlgebra.ModuleHomEnrichment

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex MaoLuBimod DGAlgebra
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}
set_option maxHeartbeats 1500000

theorem regularAction_mulElem (D : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (a : D.X.X i) (b : D.X.X j) :
    actionComponent (regularModule D) i j q h (a ⊗ₜ[R] b)=mulElem D i j q h a b := rfl

def homOpActionLinear (M : Bimod A B) (P : LeftModule A) (i j q : ℤ) (h : i+j=q) :
    B.X.X i →ₗ[R] aLinearCochains P (leftUnderlying M) j →ₗ[R] aLinearCochains P (leftUnderlying M) q where
  toFun b := {
    toFun f := moduleCochainComp f (rightModuleOperator M i b) (by omega)
    map_add' f g := Subtype.ext (Cochain.add_comp f.val g.val (rightModuleOperator M i b).val (by omega))
    map_smul' r f := Subtype.ext (Cochain.smul_comp r f.val (rightModuleOperator M i b).val (by omega)) }
  map_add' b c := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    rw [rightModuleOperator_add]
    exact Cochain.comp_add f.val _ _ (by omega)
  map_smul' r b := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    rw [rightModuleOperator_smul]
    exact Cochain.comp_smul f.val r _ (by omega)

def homOpAction (M : Bimod A B) (P : LeftModule A) (i j q : ℤ) (h : i+j=q) :
    (opposite B).X.X i ⊗ (moduleHomComplex P (leftUnderlying M)).X j ⟶
      (moduleHomComplex P (leftUnderlying M)).X q :=
  ModuleCat.ofHom (TensorProduct.lift (homOpActionLinear M P i j q h))

@[simp] theorem homOpAction_apply (M : Bimod A B) (P : LeftModule A)
    (i j q : ℤ) (h : i+j=q) (b : B.X.X i) (f : aLinearCochains P (leftUnderlying M) j) :
    homOpAction M P i j q h (b ⊗ₜ[R] f)=moduleCochainComp f (rightModuleOperator M i b) (by omega) :=
  TensorProduct.lift.tmul b f

def homOpGradedAction (M : Bimod A B) (P : LeftModule A) :
    GradedAction (opposite B) (moduleHomComplex P (leftUnderlying M)) where
  component := homOpAction M P
  comm_d i j q h := by
    subst q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b f
    have hd := moduleCochainComp_δ f (rightModuleOperator M i b) (show j+i=i+j by omega)
    rw [rightModuleOperator_d] at hd
    simpa [ModuleCat.comp_apply,homOpAction_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,ModuleCat.MonoidalCategory.whiskerLeft_apply] using hd
  unit_smul j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    simp only [ModuleCat.comp_apply,ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,homOpAction_apply,rightModuleOperator_unit]
    apply Subtype.ext
    simp [moduleCochainComp,homIdentity]
  mul_smul i j k q h := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro bc f
    refine TensorProduct.induction_on bc ?_ ?_ ?_
    · simp
    · intro b c
      have hh : moduleCochainComp (k:=q) f (rightModuleOperator M (i+j) (mulElem (opposite B) i j (i+j) rfl b c)) (by omega)=
        moduleCochainComp (k:=q) (moduleCochainComp (k:=j+k) f (rightModuleOperator M j c) (by omega))
          (rightModuleOperator M i b) (by omega) := by
        rw [moduleCochainComp_assoc,rightModuleOperator_mul] <;> omega
      simpa only [ModuleCat.comp_apply,ModuleCat.MonoidalCategory.whiskerRight_apply,
        ModuleCat.MonoidalCategory.whiskerLeft_apply,ModuleCat.MonoidalCategory.associator_hom_apply,
        homOpAction_apply,regularAction_mulElem] using hh
    · intro x y hx hy
      simp only [map_add,TensorProduct.add_tmul,hx,hy]

/-- Hom from a left DG module into an actual bimodule, with its full right DG action. -/
def homRightModule (M : Bimod A B) (P : LeftModule A) : RightModule B :=
  leftAsRight (homOpGradedAction M P).toModule

end
end MaoLuDual
