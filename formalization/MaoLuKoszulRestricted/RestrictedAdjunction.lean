import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Adjunction.Basic

namespace MaoLuKoszulRestricted
open CategoryTheory
noncomputable section
variable {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}

def restrictedFunctor (F : C ⥤ D) (P : ObjectProperty C) (Q : ObjectProperty D)
    (hF : ∀ X, P X → Q (F.obj X)) : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ F) (fun X => hF X.obj X.property)

def restrictedUnitIso (adj : F ⊣ G)
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (hF : ∀ X, P X → Q (F.obj X)) (hG : ∀ Y, Q Y → P (G.obj Y))
    (hη : ∀ X, P X → IsIso (adj.unit.app X)) :
    𝟭 P.FullSubcategory ≅ restrictedFunctor F P Q hF ⋙ restrictedFunctor G Q P hG :=
  NatIso.ofComponents (fun X => by
    letI := hη X.obj X.property
    exact ObjectProperty.isoMk P (asIso (adj.unit.app X.obj))) (by
      intro X Y f
      exact adj.unit.naturality f)

def restrictedCounitIso (adj : F ⊣ G)
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (hF : ∀ X, P X → Q (F.obj X)) (hG : ∀ Y, Q Y → P (G.obj Y))
    (hε : ∀ Y, Q Y → IsIso (adj.counit.app Y)) :
    restrictedFunctor G Q P hG ⋙ restrictedFunctor F P Q hF ≅ 𝟭 Q.FullSubcategory :=
  NatIso.ofComponents (fun Y => by
    letI := hε Y.obj Y.property
    exact ObjectProperty.isoMk Q (asIso (adj.counit.app Y.obj))) (by
      intro X Y f
      exact adj.counit.naturality f)

/-- Restrict the given adjunction using its own invertible unit and counit.
No replacement by unrelated objectwise isomorphisms is made. -/
def restrictedAdjunctionEquivalence (adj : F ⊣ G)
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (hF : ∀ X, P X → Q (F.obj X)) (hG : ∀ Y, Q Y → P (G.obj Y))
    (hη : ∀ X, P X → IsIso (adj.unit.app X))
    (hε : ∀ Y, Q Y → IsIso (adj.counit.app Y)) : P.FullSubcategory ≌ Q.FullSubcategory where
  functor := restrictedFunctor F P Q hF
  inverse := restrictedFunctor G Q P hG
  unitIso := restrictedUnitIso adj P Q hF hG hη
  counitIso := restrictedCounitIso adj P Q hF hG hε
  functor_unitIso_comp X := by
    change F.map (adj.unit.app X.obj) ≫ adj.counit.app (F.obj X.obj) = 𝟙 (F.obj X.obj)
    exact adj.left_triangle_components X.obj

end
end MaoLuKoszulRestricted
