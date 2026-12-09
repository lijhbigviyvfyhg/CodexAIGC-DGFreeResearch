import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Opposites

namespace MaoLuKoszulRestricted
open CategoryTheory
noncomputable section
variable {C : Type*} [Category C]

def oppositeObjects (P : ObjectProperty C) : ObjectProperty Cᵒᵖ := fun X => P X.unop

def oppositeSubcategoryFunctor (P : ObjectProperty C) :
    (oppositeObjects P).FullSubcategory ⥤ P.FullSubcategoryᵒᵖ where
  obj X := Opposite.op ⟨X.obj.unop,X.property⟩
  map f := f.unop.op

def oppositeSubcategoryInverse (P : ObjectProperty C) :
    P.FullSubcategoryᵒᵖ ⥤ (oppositeObjects P).FullSubcategory where
  obj X := ⟨Opposite.op X.unop.obj,X.unop.property⟩
  map f := f.unop.op

def oppositeSubcategoryEquivalence (P : ObjectProperty C) :
    (oppositeObjects P).FullSubcategory ≌ P.FullSubcategoryᵒᵖ where
  functor := oppositeSubcategoryFunctor P
  inverse := oppositeSubcategoryInverse P
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    simp [oppositeSubcategoryFunctor,oppositeSubcategoryInverse])
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    simp [oppositeSubcategoryFunctor,oppositeSubcategoryInverse])
  functor_unitIso_comp X := Category.id_comp _

end
end MaoLuKoszulRestricted
