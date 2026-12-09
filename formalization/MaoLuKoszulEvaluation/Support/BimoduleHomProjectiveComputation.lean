import MaoLuKoszulEvaluation.Support.BimoduleHomDGFunctor
import DGAlgebra.ModuleHomQuasiIso

/-! Full two-sided Hom computes on every target when the source is one-sided K-projective. -/

universe u
open CategoryTheory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B A : Algebra R}

theorem bimoduleHomWithRightDGFunctor_quasiIso (P : Bimod B A) (C : Algebra R)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    {M N : LeftModule (envelopingAlgebra B C)} (f : M ⟶ N) (hf : IsQuasiIso f) :
    IsQuasiIso ((bimoduleHomWithRightDGFunctor P C).toFunctor.map f) := by
  change QuasiIso (((bimoduleHomModuleFunctor P).map
    (bimoduleLeftMap ((bimoduleEnvelopingEquivalence B C).inverse.map f))).hom)
  rw [bimoduleHomModuleFunctor_map_hom]
  exact moduleHomPostcomp_quasiIso (InternalBimodule.toLeftModule P) hP _ hf

theorem bimoduleHomWithRightDGFunctor_homotopy_inverts (P : Bimod B A) (C : Algebra R)
    (hP : IsKProjective (InternalBimodule.toLeftModule P)) :
    (homotopyQuasiIsomorphisms (envelopingAlgebra B C)).IsInvertedBy
      ((bimoduleHomWithRightDGFunctor P C).toHomotopy ⋙ homotopyToDerived (envelopingAlgebra A C)) := by
  rintro ⟨M⟩ ⟨N⟩ f hf
  obtain ⟨f, rfl⟩ := (toModuleHomotopy (envelopingAlgebra B C)).map_surjective f
  apply (NatIso.isIso_map_iff (Functor.isoWhiskerRight
    (bimoduleHomWithRightDGFunctor P C).toHomotopyFactors (homotopyToDerived (envelopingAlgebra A C))) f).2
  exact (strictToHomotopyDerived_map_isIso_iff _ _).2
    (bimoduleHomWithRightDGFunctor_quasiIso P C hP f
      ((toModuleHomotopy_mem_quasiIso_iff _ f).1 hf))

theorem envelopingHomRightDerivedUnit_isIso_of_projective (P : Bimod B A) (C : Algebra R)
    (hP : IsKProjective (InternalBimodule.toLeftModule P)) :
    IsIso (envelopingHomRightDerivedUnit P C) := by
  have h (M : ModuleHomotopyCategory (envelopingAlgebra B C)) :
      IsIso ((envelopingHomRightDerivedUnit P C).app M) := by
    rw [(bimoduleHomWithRightDGFunctor P C).rightDerivedUnit_app]
    exact bimoduleHomWithRightDGFunctor_homotopy_inverts P C hP _
      (injectiveDerivedSectionUnit_quasiIso (envelopingAlgebra B C) M)
  letI := h
  exact NatIso.isIso_of_isIso_app _

def envelopingHomProjectiveFactors (P : Bimod B A) (C : Algebra R)
    (hP : IsKProjective (InternalBimodule.toLeftModule P)) :
    (bimoduleHomWithRightDGFunctor P C).toHomotopy ⋙ homotopyToDerived (envelopingAlgebra A C) ≅
      homotopyToDerived (envelopingAlgebra B C) ⋙ envelopingHomRightDerived P C := by
  letI := envelopingHomRightDerivedUnit_isIso_of_projective P C hP
  exact asIso (envelopingHomRightDerivedUnit P C)

def envelopingHomRightDerivedProjectiveIso (P : Bimod B A) (C : Algebra R)
    (hP : IsKProjective (InternalBimodule.toLeftModule P)) (N : LeftModule (envelopingAlgebra B C)) :
    (strictToHomotopyDerived (envelopingAlgebra A C)).obj ((bimoduleHomWithRightDGFunctor P C).toFunctor.obj N) ≅
      (envelopingHomRightDerived P C).obj ((strictToHomotopyDerived (envelopingAlgebra B C)).obj N) := by
  letI := envelopingHomRightDerivedUnit_isIso_of_projective P C hP
  exact asIso ((envelopingHomRightDerivedUnit P C).app ((toModuleHomotopy (envelopingAlgebra B C)).obj N))

end DGAlgebra
