import MaoLuDGSupport.RelativeTensorHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def relativeTensorHomotopyCovariant (M : RightModule A) :
    ModuleHomotopyCategory A ⥤ HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation A)
    (relativeTensorCovariant M ⋙ HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ))
    (fun _ _ _ _ h => by
      obtain ⟨hh⟩ := h.relativeTensor M
      exact HomotopyCategory.eq_of_homotopy _ _ hh)

def relativeTensorHomotopyCovariantFactors (M : RightModule A) :
    toModuleHomotopy A ⋙ relativeTensorHomotopyCovariant M ≅
      relativeTensorCovariant M ⋙ HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift.isLift _ _ _

def relativeTensorHomotopyMap {M M' : RightModule A} (f : M ⟶ M') :
    relativeTensorHomotopyCovariant M ⟶ relativeTensorHomotopyCovariant M' where
  app N := (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
    (relativeTensorMap f (𝟙 N.as))
  naturality := by
    rintro ⟨N⟩ ⟨N'⟩ g
    obtain ⟨g, rfl⟩ := (toModuleHomotopy A).map_surjective g
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (relativeTensorMap (𝟙 M) g) ≫
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (relativeTensorMap f (𝟙 N')) =
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (relativeTensorMap f (𝟙 N)) ≫
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (relativeTensorMap (𝟙 M') g)
    rw [← Functor.map_comp, ← Functor.map_comp, ← relativeTensorMap_comp,
      ← relativeTensorMap_comp]
    simp only [Category.id_comp, Category.comp_id]

def relativeTensorRightHomotopyStrict (A : Algebra R) : RightModule A ⥤
    ModuleHomotopyCategory A ⥤ HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) where
  obj := relativeTensorHomotopyCovariant
  map := relativeTensorHomotopyMap
  map_id M := by
    apply NatTrans.ext
    funext N
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
      (relativeTensorMap (𝟙 M) (𝟙 N.as)) = 𝟙 _
    rw [relativeTensorMap_id, CategoryTheory.Functor.map_id]
  map_comp f g := by
    apply NatTrans.ext
    funext N
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
      (relativeTensorMap (f ≫ g) (𝟙 N.as)) = _
    rw [show 𝟙 N.as = 𝟙 N.as ≫ 𝟙 N.as from (Category.id_comp _).symm,
      relativeTensorMap_comp, Functor.map_comp]
    rfl

def relativeTensorHomotopyFunctor (A : Algebra R) : ModuleHomotopyCategory (oppositeAlgebra A) ⥤
    ModuleHomotopyCategory A ⥤ HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation (oppositeAlgebra A))
    ((rightModuleOppositeEquivalence A).inverse ⋙ relativeTensorRightHomotopyStrict A)
    (fun _ _ _ _ h => by
      apply NatTrans.ext
      funext N
      obtain ⟨hh⟩ := (rightModuleInverse_homotopic h).relativeTensor N.as
      exact HomotopyCategory.eq_of_homotopy _ _ hh)

def relativeTensorHomotopyFunctorFactors (A : Algebra R) :
    toModuleHomotopy (oppositeAlgebra A) ⋙ relativeTensorHomotopyFunctor A ≅
      (rightModuleOppositeEquivalence A).inverse ⋙ relativeTensorRightHomotopyStrict A :=
  CategoryTheory.Quotient.lift.isLift _ _ _

end DGAlgebra
