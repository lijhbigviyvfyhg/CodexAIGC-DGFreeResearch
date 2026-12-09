import DGAlgebra.ModuleFiber
import DGAlgebra.ModuleResolvingSubcategory

universe u
open CategoryTheory HomologicalComplex
open CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {M N P : LeftModule A}

theorem moduleFiber_homotopyLift (f : M ⟶ N) (g : P ⟶ M)
    (hg : ModuleHomotopic (g ≫ f) 0) :
    ∃ h : P ⟶ moduleFiber f, ModuleHomotopic (h ≫ moduleFiberProjection f) g := by
  have hz : (toModuleHomotopy A).map g ≫ (toModuleHomotopy A).map f = 0 := by
    rw [← Functor.map_comp, (toModuleHomotopy_map_eq_iff A _ _).2 hg, Functor.map_zero]
  obtain ⟨h, hh⟩ := (homotopyFiberTriangle f).coyoneda_exact₂
    (homotopyFiberTriangle_distinguished f) ((toModuleHomotopy A).map g) hz
  obtain ⟨h, rfl⟩ := (toModuleHomotopy A).map_surjective h
  refine ⟨h, (toModuleHomotopy_map_eq_iff A _ _).1 ?_⟩
  rw [Functor.map_comp]
  exact hh.symm

theorem isKInjective_moduleFiber (f : M ⟶ N) (hM : IsKInjective M) (hN : IsKInjective N) :
    IsKInjective (moduleFiber f) := by
  apply (isKInjective_iff _).2
  exact (homotopyKInjective A).ext_of_isTriangulatedClosed₁
    (homotopyFiberTriangle f) (homotopyFiberTriangle_distinguished f)
    ((isKInjective_iff M).1 hM) ((isKInjective_iff N).1 hN)

end DGAlgebra

