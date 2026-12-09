import DGAlgebra.ModuleHomPreEnrichment
import Mathlib.Algebra.Homology.HomotopyCategory

/-! The A-linear Hom bifunctor on the genuine homotopy categories. -/

universe u

open CategoryTheory

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleHomHomotopyCovariant (M : LeftModule A) :
    ModuleHomotopyCategory A ⥤ HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation A)
    (moduleHomCovariant M ⋙ HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ))
    (fun _ _ _ _ h => by
      obtain ⟨hh⟩ := h.homPostcomp M
      exact HomotopyCategory.eq_of_homotopy _ _ hh)

def moduleHomHomotopyCovariantFactors (M : LeftModule A) :
    toModuleHomotopy A ⋙ moduleHomHomotopyCovariant M ≅
      moduleHomCovariant M ⋙ HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift.isLift _ _ _

def moduleHomHomotopyPrecomp {M M' : LeftModule A} (f : M' ⟶ M) :
    moduleHomHomotopyCovariant M ⟶ moduleHomHomotopyCovariant M' where
  app N := (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
    (moduleHomPrecomp f N.as)
  naturality := by
    rintro ⟨N⟩ ⟨N'⟩ g
    obtain ⟨g, rfl⟩ := (toModuleHomotopy A).map_surjective g
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (moduleHomPostcomp M g) ≫
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (moduleHomPrecomp f N') =
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (moduleHomPrecomp f N) ≫
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (moduleHomPostcomp M' g)
    rw [← Functor.map_comp, ← Functor.map_comp, moduleHomPrecomp_postcomp]

def moduleHomHomotopyContravariantStrict (A : Algebra R) :
    LeftModule A ⥤
      (ModuleHomotopyCategory A ⥤ HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ))ᵒᵖ where
  obj M := Opposite.op (moduleHomHomotopyCovariant M)
  map f := (moduleHomHomotopyPrecomp f).op
  map_id M := by
    apply Quiver.Hom.unop_inj
    apply NatTrans.ext
    funext N
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
      (moduleHomPrecomp (𝟙 M) N.as) = 𝟙 _
    rw [moduleHomPrecomp_id, CategoryTheory.Functor.map_id]
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply NatTrans.ext
    funext N
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
      (moduleHomPrecomp (f ≫ g) N.as) = _
    rw [moduleHomPrecomp_comp, Functor.map_comp]
    rfl

def moduleHomHomotopyContravariant (A : Algebra R) :
    ModuleHomotopyCategory A ⥤
      (ModuleHomotopyCategory A ⥤ HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ))ᵒᵖ :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation A)
    (moduleHomHomotopyContravariantStrict A) (fun _ _ _ _ h => by
      apply Quiver.Hom.unop_inj
      apply NatTrans.ext
      funext N
      obtain ⟨hh⟩ := h.homPrecomp N.as
      exact HomotopyCategory.eq_of_homotopy _ _ hh)

def moduleHomHomotopyFunctor (A : Algebra R) :
    (ModuleHomotopyCategory A)ᵒᵖ ⥤
      ModuleHomotopyCategory A ⥤ HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) :=
  (moduleHomHomotopyContravariant A).leftOp

instance moduleHomHomotopyCovariant_additive (M : LeftModule A) :
    (moduleHomHomotopyCovariant M).Additive where
  map_add := by
    rintro ⟨N⟩ ⟨N'⟩ f g
    obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
    obtain ⟨g, rfl⟩ := (toModuleHomotopy A).map_surjective g
    rw [← Functor.map_add]
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
      ((moduleHomCovariant M).map (f + g)) = _
    rw [Functor.map_add, Functor.map_add]
    rfl

end DGAlgebra
