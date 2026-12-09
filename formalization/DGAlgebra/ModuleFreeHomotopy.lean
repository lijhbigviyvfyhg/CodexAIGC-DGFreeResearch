import DGAlgebra.ModuleFreeHom
import Mathlib.Algebra.Homology.HomotopyCategory

/-! The free/forgetful adjunction on the actual homotopy categories of DG modules. -/

universe u

open CategoryTheory HomologicalComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

def freeModuleHomotopyFunctor :
    HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) ⥤ ModuleHomotopyCategory A :=
  CategoryTheory.Quotient.lift (homotopic (ModuleCat R) (ComplexShape.up ℤ))
    (freeModuleFunctor A ⋙ toModuleHomotopy A) (by
      rintro _ _ f g ⟨h⟩
      exact (toModuleHomotopy_map_eq_iff A _ _).2 (freeModuleFunctor_homotopy A h))

def freeModuleHomotopyFactors :
    HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ) ⋙ freeModuleHomotopyFunctor A ≅
      freeModuleFunctor A ⋙ toModuleHomotopy A :=
  CategoryTheory.Quotient.lift.isLift _ _ _

def forgetModuleHomotopyFunctor :
    ModuleHomotopyCategory A ⥤ HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation A)
    (forgetModule A ⋙ HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)) (by
      intro M N f g h
      obtain ⟨hh⟩ := h.underlying
      exact HomotopyCategory.eq_of_homotopy f.hom g.hom hh)

def forgetModuleHomotopyFactors :
    toModuleHomotopy A ⋙ forgetModuleHomotopyFunctor A ≅
      forgetModule A ⋙ HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift.isLift _ _ _

def freeModuleHomotopyUnit :
    𝟭 (HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)) ⟶
      freeModuleHomotopyFunctor A ⋙ forgetModuleHomotopyFunctor A where
  app K := (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
    ((freeModuleAdjunction A).unit.app K.as)
  naturality := by
    rintro ⟨K⟩ ⟨L⟩ f
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map_surjective f
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f ≫
        (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
          ((freeModuleAdjunction A).unit.app L) =
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
          ((freeModuleAdjunction A).unit.app K) ≫
        (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
          (((freeModuleFunctor A).map f).hom)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
      ((freeModuleAdjunction A).unit.naturality f)

def freeModuleHomotopyCounit :
    forgetModuleHomotopyFunctor A ⋙ freeModuleHomotopyFunctor A ⟶
      𝟭 (ModuleHomotopyCategory A) where
  app M := (toModuleHomotopy A).map ((freeModuleAdjunction A).counit.app M.as)
  naturality := by
    rintro ⟨M⟩ ⟨N⟩ f
    obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
    change (toModuleHomotopy A).map ((freeModuleFunctor A).map f.hom) ≫
        (toModuleHomotopy A).map ((freeModuleAdjunction A).counit.app N) =
      (toModuleHomotopy A).map ((freeModuleAdjunction A).counit.app M) ≫
        (toModuleHomotopy A).map f
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (toModuleHomotopy A).map ((freeModuleAdjunction A).counit.naturality f)

def freeModuleHomotopyAdjunction : freeModuleHomotopyFunctor A ⊣ forgetModuleHomotopyFunctor A where
  unit := freeModuleHomotopyUnit A
  counit := freeModuleHomotopyCounit A
  left_triangle_components := by
    rintro ⟨K⟩
    change (toModuleHomotopy A).map ((freeModuleFunctor A).map
        ((freeModuleAdjunction A).unit.app K)) ≫
      (toModuleHomotopy A).map ((freeModuleAdjunction A).counit.app
        ((freeModuleFunctor A).obj K)) = 𝟙 _
    rw [← Functor.map_comp, (freeModuleAdjunction A).left_triangle_components]
    exact CategoryTheory.Functor.map_id (toModuleHomotopy A) _
  right_triangle_components := by
    rintro ⟨M⟩
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        ((freeModuleAdjunction A).unit.app M.X) ≫
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (((freeModuleAdjunction A).counit.app M).hom) = 𝟙 _
    have h : (freeModuleAdjunction A).unit.app M.X ≫
        (((freeModuleAdjunction A).counit.app M).hom) = 𝟙 M.X :=
      (freeModuleAdjunction A).right_triangle_components M
    rw [← Functor.map_comp, h]
    exact CategoryTheory.Functor.map_id
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)) _

end DGAlgebra
