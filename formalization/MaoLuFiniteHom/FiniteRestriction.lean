import MaoLuFiniteHom.EquivalenceTransport

namespace MaoLuFiniteHom
open CategoryTheory DGAlgebra MaoLuFiniteCohomology
noncomputable section
universe u v w z
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]

def propertyRestrictionFunctor (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D)
    (h : ∀ X, P X → Q (F.obj X)) : P.FullSubcategory ⥤ Q.FullSubcategory where
  obj X := ⟨F.obj X.obj, h X.obj X.property⟩
  map f := F.map f
  map_id X := F.map_id X.obj
  map_comp f g := F.map_comp f g

/-- Restrict an actual equivalence using a proved object criterion. -/
def propertyRestrictionEquivalence (P : ObjectProperty C) (Q : ObjectProperty D)
    [Q.IsClosedUnderIsomorphisms] (F : C ≌ D) (h : ∀ X, P X ↔ Q (F.functor.obj X)) :
    P.FullSubcategory ≌ Q.FullSubcategory where
  functor := propertyRestrictionFunctor P Q F.functor (fun X => (h X).1)
  inverse := propertyRestrictionFunctor Q P F.inverse (fun X hX =>
    (h (F.inverse.obj X)).2 (Q.prop_of_iso (F.counitIso.app X).symm hX))
  unitIso := NatIso.ofComponents (fun X => ObjectProperty.isoMk P (F.unitIso.app X.obj)) (by
    intro X Y f
    exact F.unitIso.hom.naturality f)
  counitIso := NatIso.ofComponents (fun X => ObjectProperty.isoMk Q (F.counitIso.app X.obj)) (by
    intro X Y f
    exact F.counitIso.hom.naturality f)
  functor_unitIso_comp X := F.functor_unitIso_comp X.obj

variable {k : Type} [Field k] (A B : DGAlgebra.Algebra k)

def finiteCohomologyLinearRestriction (F : Derived A ≌ Derived B)
    [F.functor.Additive] [F.functor.Linear k] [F.functor.CommShift ℤ] :
    (finiteCohomology A).FullSubcategory ≌ (finiteCohomology B).FullSubcategory :=
  propertyRestrictionEquivalence _ _ F (finiteCohomology_linearEquivalence_iff A B F)

def finiteCohomologyLinearRestrictionForwardComparison (F : Derived A ≌ Derived B)
    [F.functor.Additive] [F.functor.Linear k] [F.functor.CommShift ℤ] :
    (finiteCohomologyLinearRestriction A B F).functor ⋙ (finiteCohomology B).ι ≅
      (finiteCohomology A).ι ⋙ F.functor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change F.functor.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.functor.map f
    simp only [Category.comp_id, Category.id_comp])

def finiteCohomologyLinearRestrictionInverseComparison (F : Derived A ≌ Derived B)
    [F.functor.Additive] [F.functor.Linear k] [F.functor.CommShift ℤ] :
    (finiteCohomologyLinearRestriction A B F).inverse ⋙ (finiteCohomology A).ι ≅
      (finiteCohomology B).ι ⋙ F.inverse :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change F.inverse.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.inverse.map f
    simp only [Category.comp_id, Category.id_comp])

end
end MaoLuFiniteHom
