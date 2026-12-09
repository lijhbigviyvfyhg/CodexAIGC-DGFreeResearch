import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Equivalence

namespace MaoLuFiniteCohomology
open CategoryTheory
noncomputable section
variable {C : Type*} [Category C]

def propertyIffFunctor (P Q : ObjectProperty C) (h : ∀ X, P X ↔ Q X) :
    P.FullSubcategory ⥤ Q.FullSubcategory where
  obj X := ⟨X.obj, (h X.obj).1 X.property⟩
  map f := f

def propertyIffEquivalence (P Q : ObjectProperty C) (h : ∀ X, P X ↔ Q X) :
    P.FullSubcategory ≌ Q.FullSubcategory where
  functor := propertyIffFunctor P Q h
  inverse := propertyIffFunctor Q P (fun X => (h X).symm)
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    simp [propertyIffFunctor])
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    simp [propertyIffFunctor])
  functor_unitIso_comp X := Category.id_comp _

end
end MaoLuFiniteCohomology

