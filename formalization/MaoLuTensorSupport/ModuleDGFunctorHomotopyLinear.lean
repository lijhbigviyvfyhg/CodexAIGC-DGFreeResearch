import MaoLuDGSupport.ModuleDGFunctorHomotopy
import MaoLuDGSupport.ModuleDGFunctorLinear

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra.ModuleDGFunctor
variable {R : Type u} [CommRing R] {A : Algebra R} (F : ModuleDGFunctor A)

instance toHomotopy_linear : F.toHomotopy.Linear R where
  map_smul := by
    rintro ⟨M⟩ ⟨N⟩ f r
    obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
    rw [← Functor.map_smul]
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (F.toFunctor.map (r • f)) =
      r • (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map (F.toFunctor.map f)
    rw [Functor.map_smul, Functor.map_smul]

end DGAlgebra.ModuleDGFunctor
