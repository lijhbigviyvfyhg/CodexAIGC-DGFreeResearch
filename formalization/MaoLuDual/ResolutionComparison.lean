import MaoLuDual.HomKProjective
import MaoLuDual.InverseDual

namespace MaoLuDual
open CategoryTheory HomologicalComplex MaoLuBimod DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- Genuine strict comparison maps exist between any two K-projective resolutions. -/
theorem exists_resolution_comparison {N : LeftModule A} (ρ σ : KProjectiveResolution N) :
    ∃ f : ρ.source ⟶ σ.source, ModuleHomotopic (f ≫ σ.map) ρ.map ∧ IsQuasiIso f := by
  obtain ⟨s, hs⟩ := (homotopyKProjective_postcomp_bijective A
    ((isKProjective_iff ρ.source).1 ρ.projective) ((toModuleHomotopy A).map σ.map)
    ((toModuleHomotopy_mem_quasiIso_iff A σ.map).2 σ.quasiIso)).2
      ((toModuleHomotopy A).map ρ.map)
  obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective s
  have hhom : ModuleHomotopic (f ≫ σ.map) ρ.map :=
    (toModuleHomotopy_map_eq_iff A _ _).1 (by rw [Functor.map_comp]; exact hs)
  refine ⟨f,hhom,?_⟩
  apply (strictToHomotopyDerived_map_isIso_iff A f).1
  haveI : IsIso ((strictToHomotopyDerived A).map σ.map) :=
    (strictToHomotopyDerived_map_isIso_iff A σ.map).2 σ.quasiIso
  haveI : IsIso ((strictToHomotopyDerived A).map f ≫
      (strictToHomotopyDerived A).map σ.map) := by
    rw [← Functor.map_comp,strictToHomotopyDerived_map_eq A hhom]
    exact (strictToHomotopyDerived_map_isIso_iff A ρ.map).2 ρ.quasiIso
  exact IsIso.of_isIso_comp_right _ ((strictToHomotopyDerived A).map σ.map)

def resolutionComparison {N : LeftModule A} (ρ σ : KProjectiveResolution N) :
    ρ.source ⟶ σ.source := (exists_resolution_comparison ρ σ).choose

theorem resolutionComparison_homotopic {N : LeftModule A} (ρ σ : KProjectiveResolution N) :
    ModuleHomotopic (resolutionComparison ρ σ ≫ σ.map) ρ.map :=
  (exists_resolution_comparison ρ σ).choose_spec.1

theorem resolutionComparison_quasiIso {N : LeftModule A} (ρ σ : KProjectiveResolution N) :
    IsQuasiIso (resolutionComparison ρ σ) :=
  (exists_resolution_comparison ρ σ).choose_spec.2

/-- Changing an actual resolution gives an isomorphism of the right-derived Hom modules. -/
def homRightResolutionIso (M : Bimod A B) {N : LeftModule A}
    (ρ σ : KProjectiveResolution N) :
    (toDerivedBimodule (baseAlgebra R) B).obj (homRightModule M σ.source) ≅
      (toDerivedBimodule (baseAlgebra R) B).obj (homRightModule M ρ.source) := by
  have h := homRightPrecomp_quasiIso M (resolutionComparison ρ σ)
    (resolutionComparison_quasiIso ρ σ) ρ.projective σ.projective
  haveI := Localization.inverts (toDerivedBimodule (baseAlgebra R) B)
    (bimoduleQuasiIsomorphisms (baseAlgebra R) B) (homRightPrecomp M (resolutionComparison ρ σ)) h
  exact asIso ((toDerivedBimodule (baseAlgebra R) B).map
    (homRightPrecomp M (resolutionComparison ρ σ)))

/-- Any actual K-projective diagonal resolution computes the same inverse dualizing right module. -/
def inverseDualResolutionIso (A : DGAlgebra.Algebra R) (ρ : KProjectiveResolution (diagonal A)) :
    (toDerivedBimodule (baseAlgebra R) (enveloping A A)).obj
      (homRightModule (Bimod.regular (enveloping A A)) ρ.source) ≅ inverseDualRightDerived A :=
  homRightResolutionIso (Bimod.regular (enveloping A A)) (diagonalResolution A) ρ

end
end MaoLuDual
