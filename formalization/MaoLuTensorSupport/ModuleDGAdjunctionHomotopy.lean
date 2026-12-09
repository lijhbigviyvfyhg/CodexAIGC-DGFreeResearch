import MaoLuTensorSupport.ModuleDGAdjunction
import MaoLuTensorSupport.ModuleDGFunctorTriangulated
import MaoLuTensorSupport.ModuleDGFunctorHomotopyLinear
import MaoLuDGSupport.AdjunctionLinear
import Mathlib.CategoryTheory.Triangulated.Adjunction

universe u
open CategoryTheory HomologicalComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctor
variable {R : Type u} [CommRing R] {A : Algebra R} (F : ModuleDGFunctor A)
  {G : Complex.{u,u} R ⥤ LeftModule A} (adj : F.toFunctor ⊣ G)

def homotopyAdjunctionUnit :
    𝟭 (ModuleHomotopyCategory A) ⟶ F.toHomotopy ⋙ F.rightAdjointHomotopy adj where
  app X := (toModuleHomotopy A).map (adj.unit.app X.as)
  naturality := by
    rintro ⟨M⟩ ⟨N⟩ f
    obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
    change (toModuleHomotopy A).map f ≫ (toModuleHomotopy A).map (adj.unit.app N) =
      (toModuleHomotopy A).map (adj.unit.app M) ≫ (toModuleHomotopy A).map (G.map (F.toFunctor.map f))
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact (toModuleHomotopy A).congr_map (adj.unit.naturality f)

def homotopyAdjunctionCounit :
    F.rightAdjointHomotopy adj ⋙ F.toHomotopy ⟶ 𝟭 (HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)) where
  app X := (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map (adj.counit.app X.as)
  naturality := by
    rintro ⟨K⟩ ⟨L⟩ f
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map_surjective f
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map (F.toFunctor.map (G.map f)) ≫
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map (adj.counit.app L) =
        (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map (adj.counit.app K) ≫
          (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).congr_map (adj.counit.naturality f)

def homotopyAdjunction : F.toHomotopy ⊣ F.rightAdjointHomotopy adj where
  unit := F.homotopyAdjunctionUnit adj
  counit := F.homotopyAdjunctionCounit adj
  left_triangle_components X := by
    rcases X with ⟨M⟩
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (F.toFunctor.map (adj.unit.app M)) ≫
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (adj.counit.app (F.toFunctor.obj M)) = 𝟙 _
    rw [← Functor.map_comp, adj.left_triangle_components]
    exact (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map_id _
  right_triangle_components X := by
    rcases X with ⟨K⟩
    change (toModuleHomotopy A).map (adj.unit.app (G.obj K)) ≫
      (toModuleHomotopy A).map (G.map (adj.counit.app K)) = 𝟙 _
    rw [← Functor.map_comp, adj.right_triangle_components]
    exact (toModuleHomotopy A).map_id _

instance rightAdjointHomotopy_additive : (F.rightAdjointHomotopy adj).Additive :=
  (F.homotopyAdjunction adj).right_adjoint_additive

instance rightAdjointHomotopy_linear : (F.rightAdjointHomotopy adj).Linear R :=
  adjunction_right_linear R (F.homotopyAdjunction adj)

instance rightAdjointHomotopy_commShift : (F.rightAdjointHomotopy adj).CommShift ℤ :=
  (F.homotopyAdjunction adj).rightAdjointCommShift ℤ

instance homotopyAdjunction_commShift : (F.homotopyAdjunction adj).CommShift ℤ :=
  (F.homotopyAdjunction adj).commShift_of_leftAdjoint ℤ

instance rightAdjointHomotopy_isTriangulated : (F.rightAdjointHomotopy adj).IsTriangulated :=
  (F.homotopyAdjunction adj).isTriangulated_rightAdjoint

end DGAlgebra.ModuleDGFunctor
