import DGAlgebra.DerivedLinear
import MaoLuScalarSupport.ComplexCohomologyLinear

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

instance moduleCohomology_linear (n : ℤ) : (moduleCohomology A n).Linear R := by
  dsimp only [moduleCohomology]
  infer_instance

instance homotopyModuleCohomology_linear (n : ℤ) : (homotopyModuleCohomology A n).Linear R := by
  letI : (toModuleHomotopy A ⋙ homotopyModuleCohomology A n).Linear R :=
    Functor.linear_of_iso R (homotopyModuleCohomologyFactors A n).symm
  exact functor_linear_of_essSurj_comp R (toModuleHomotopy A) (homotopyModuleCohomology A n)

instance homotopyDerivedCohomology_linear (n : ℤ) : (homotopyDerivedCohomology A n).Linear R := by
  letI : Localization.Lifting (homotopyToDerived A) (homotopyQuasiIsomorphisms A)
      (homotopyModuleCohomology A n) (homotopyDerivedCohomology A n) :=
    ⟨homotopyDerivedCohomologyFactors A n⟩
  exact (Localization.functor_linear_iff (homotopyToDerived A) (homotopyQuasiIsomorphisms A) R
    (homotopyModuleCohomology A n) (homotopyDerivedCohomology A n)).1 inferInstance

instance derivedCohomology_linear (n : ℤ) : (derivedCohomology A n).Linear R := by
  letI : Localization.Lifting (toDerived A) (quasiIsomorphisms A)
      (moduleCohomology A n) (derivedCohomology A n) := ⟨derivedCohomologyFactors A n⟩
  exact (Localization.functor_linear_iff (toDerived A) (quasiIsomorphisms A) R
    (moduleCohomology A n) (derivedCohomology A n)).1 inferInstance

end DGAlgebra
