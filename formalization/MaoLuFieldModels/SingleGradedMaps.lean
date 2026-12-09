import MaoLuFieldModels.GradedLimits
import Mathlib.CategoryTheory.GradedObject.Single

namespace MaoLuFieldModels
open CategoryTheory CategoryTheory.Limits
noncomputable section
variable {k : Type} [Field k]

abbrev gradedUnit (p : ℤ) : GradedObject ℤ (ModuleCat.{0} k) :=
  (GradedObject.single p).obj (ModuleCat.of k k)

def gradedSingleMap (p : ℤ) {V : GradedObject ℤ (ModuleCat.{0} k)} (f : ModuleCat.of k k⟶V p) :
    gradedUnit p⟶V := fun q =>
  if h : q=p then
    (GradedObject.singleObjApplyIsoOfEq p (ModuleCat.of k k) q h).hom≫f≫eqToHom (congrArg V h).symm
  else 0

theorem gradedSingleMap_self (p : ℤ) {V : GradedObject ℤ (ModuleCat.{0} k)} (f : ModuleCat.of k k⟶V p) :
    (GradedObject.singleObjApplyIso p (ModuleCat.of k k)).inv≫gradedSingleMap p f p=f := by
  simp only [gradedSingleMap,dif_pos rfl,eqToHom_refl,Category.comp_id]
  exact Iso.inv_hom_id_assoc _ _

theorem gradedUnit_hom_ext (p : ℤ) {V : GradedObject ℤ (ModuleCat.{0} k)}
    (f g : gradedUnit p⟶V) (hfg : f p=g p) : f=g := by
  apply GradedObject.hom_ext
  intro q
  by_cases h : q=p
  · subst q
    exact hfg
  · exact (GradedObject.isInitialSingleObjApply p (ModuleCat.of k k) q h).hom_ext _ _

theorem gradedSingleMap_comp (p : ℤ) {V W : GradedObject ℤ (ModuleCat.{0} k)}
    (f : ModuleCat.of k k⟶V p) (g : V⟶W) : gradedSingleMap p f≫g=gradedSingleMap p (f≫g p) := by
  apply gradedUnit_hom_ext p
  apply (cancel_epi (GradedObject.singleObjApplyIso p (ModuleCat.of k k)).inv).mp
  change (GradedObject.singleObjApplyIso p (ModuleCat.of k k)).inv≫(gradedSingleMap p f p≫g p)=_
  rw [←Category.assoc,gradedSingleMap_self,gradedSingleMap_self]

end
end MaoLuFieldModels
