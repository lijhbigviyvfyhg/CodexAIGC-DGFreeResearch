import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Abelian

namespace MaoLuFieldModels
open CategoryTheory CategoryTheory.Limits
noncomputable section
variable {k : Type} [Field k]

instance gradedModule_preadditive : Preadditive (GradedObject ℤ (ModuleCat.{0} k)) where
  homGroup V W := inferInstanceAs (AddCommGroup (∀ i : ℤ, V i⟶W i))
  add_comp _ _ _ f g h := funext (fun i => Preadditive.add_comp _ _ _ (f i) (g i) (h i))
  comp_add _ _ _ f g h := funext (fun i => Preadditive.comp_add _ _ _ (f i) (g i) (h i))

instance gradedModule_hasColimitsOfShape (J : Type) [SmallCategory J] :
    HasColimitsOfShape J (GradedObject ℤ (ModuleCat.{0} k)) where
  has_colimit F := by
    change HasColimit (F : J⥤∀ _ : ℤ, ModuleCat.{0} k)
    exact CategoryTheory.pi.hasColimit_of_hasColimit_comp_eval

instance gradedModule_hasLimitsOfShape (J : Type) [SmallCategory J] :
    HasLimitsOfShape J (GradedObject ℤ (ModuleCat.{0} k)) where
  has_limit F := by
    change HasLimit (F : J⥤∀ _ : ℤ, ModuleCat.{0} k)
    exact CategoryTheory.pi.hasLimit_of_hasLimit_comp_eval

instance gradedModule_hasColimits : HasColimitsOfSize.{0,0} (GradedObject ℤ (ModuleCat.{0} k)) where
  has_colimits_of_shape J := inferInstance

instance gradedModule_hasLimits : HasLimitsOfSize.{0,0} (GradedObject ℤ (ModuleCat.{0} k)) where
  has_limits_of_shape J := inferInstance

end
end MaoLuFieldModels
