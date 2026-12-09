import MaoLuFiniteCohomology.Support.ModuleAbelian
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

universe u
open CategoryTheory HomologicalComplex Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

instance forgetModule_preservesFiniteLimits : PreservesFiniteLimits (forgetModule A) :=
  Functor.preservesFiniteLimits_of_preservesKernels (forgetModule A)

instance forgetModule_preservesFiniteColimits : PreservesFiniteColimits (forgetModule A) :=
  Functor.preservesFiniteColimits_of_preservesCokernels (forgetModule A)

theorem moduleShortComplex_exact_iff_underlying (S : ShortComplex (LeftModule A)) :
    S.Exact ↔ (S.map (forgetModule A)).Exact :=
  ⟨fun h => h.map (forgetModule A), (forgetModule A).reflects_exact_of_faithful S⟩

theorem moduleShortExact_iff_underlying (S : ShortComplex (LeftModule A)) :
    S.ShortExact ↔ (S.map (forgetModule A)).ShortExact := by
  constructor
  · intro h
    exact h.map_of_exact (forgetModule A)
  · intro h
    exact {
      exact := (forgetModule A).reflects_exact_of_faithful S h.exact
      mono_f := (forgetModule A).mono_of_mono_map h.mono_f
      epi_g := (forgetModule A).epi_of_epi_map h.epi_g }

theorem moduleShortExact_iff_degreewise (S : ShortComplex (LeftModule A)) :
    S.ShortExact ↔ ∀ n : ℤ,
      ((S.map (forgetModule A)).map (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) n)).ShortExact :=
  (moduleShortExact_iff_underlying A S).trans
    (HomologicalComplex.shortExact_iff_degreewise_shortExact _)

end DGAlgebra

