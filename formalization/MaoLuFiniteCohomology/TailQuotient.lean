import MaoLuFiniteCohomology.TailExact
import MaoLuFiniteCohomology.Support.ModuleShortExactTriangle

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DGAlgebra HomologicalComplex
noncomputable section
variable {k : Type} [CommRing k] {A : DGAlgebra.Algebra k} {M : LeftModule A}

def submoduleQuotient (S : DGSubmodule M) : LeftModule A := cokernel S.inclusion

def submoduleQuotientProjection (S : DGSubmodule M) : M ⟶ submoduleQuotient S :=
  cokernel.π S.inclusion

def submoduleQuotientSequence (S : DGSubmodule M) : ShortComplex (LeftModule A) :=
  ShortComplex.mk S.inclusion (submoduleQuotientProjection S) (cokernel.condition _)

theorem submoduleQuotientSequence_shortExact (S : DGSubmodule M) :
    (submoduleQuotientSequence S).ShortExact := {
  exact := ShortComplex.exact_cokernel S.inclusion
  mono_f := by change Mono S.inclusion; infer_instance
  epi_g := by change Epi (cokernel.π S.inclusion); infer_instance }

theorem submoduleQuotientProjection_quasiIso (S : DGSubmodule M)
    (hS : ∀ q : ℤ, S.complex.ExactAt q) : IsQuasiIso (submoduleQuotientProjection S) := by
  let seq := submoduleQuotientSequence S
  let hex := submoduleQuotientSequence_shortExact S
  let T := moduleShortExactTriangle seq hex
  have hT := moduleShortExactTriangle_distinguished seq hex
  have hz : IsZero ((strictToHomotopyDerived A).obj S.toModule) := by
    apply (homotopyDerived_isZero_iff A _).2
    intro q
    let e := (homotopyDerivedCohomologyFactors A q).app ((toModuleHomotopy A).obj S.toModule) ≪≫
      (homotopyModuleCohomologyFactors A q).app S.toModule
    exact (hS q).isZero_homology.of_iso e
  have hi : IsIso ((strictToHomotopyDerived A).map (submoduleQuotientProjection S)) :=
    (T.isZero₁_iff_isIso₂ hT).1 hz
  exact (strictToHomotopyDerived_map_isIso_iff A _).1 hi

variable {D : MaoLuDG.DGData k}

theorem originalTailQuotient_above (M : LeftModule (MaoLuExt.dgAlgebra D)) (N : ℤ)
    (S : Submodule k (M.X.X N)) (q : ℤ) (hq : N < q) :
    IsZero ((submoduleQuotient (originalTail M N S)).X.X q) := by
  let T := originalTail M N S
  let f := T.inclusion
  let g := submoduleQuotientProjection T
  have hex := (moduleShortExact_iff_degreewise (MaoLuExt.dgAlgebra D)
    (submoduleQuotientSequence T)).1 (submoduleQuotientSequence_shortExact T) q
  letI : Epi (g.hom.f q) := hex.epi_g
  letI : Epi (f.hom.f q) := (ModuleCat.epi_iff_surjective _).2 (by
    intro x
    have hx : x ∈ T.component q := by
      change x ∈ (originalTail M N S).component q
      rw [originalTail_above M N S hq]
      trivial
    exact ⟨⟨x, hx⟩, rfl⟩)
  have hcomp : f.hom.f q ≫ g.hom.f q = 0 :=
    congrArg (fun t : T.toModule ⟶ submoduleQuotient T => t.hom.f q) (cokernel.condition T.inclusion)
  have hg : g.hom.f q = 0 := (cancel_epi (f.hom.f q)).1 (by rw [comp_zero]; exact hcomp)
  apply (IsZero.iff_id_eq_zero _).2
  apply (cancel_epi (g.hom.f q)).1
  rw [Category.comp_id, comp_zero, hg]

end
end MaoLuFiniteCohomology

