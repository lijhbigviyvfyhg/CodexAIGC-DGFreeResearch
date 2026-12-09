import MaoLuBimoduleBidual
import MaoLuKoszulEvaluation.Support.BimoduleHomProjectiveComputation

namespace MaoLuKoszulEvaluation
open CategoryTheory HomologicalComplex DGAlgebra MaoLuTensorAction
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def moduleHomFunctor (P : Bimod B A) : Derived B ⥤ Derived A :=
  (derivedEquivalence B).functor ⋙ (derivedBimoduleHom P ⋙ (derivedEquivalence A).inverse)

instance moduleHomFunctor_additive (P : Bimod B A) : (moduleHomFunctor P).Additive := by
  unfold moduleHomFunctor
  infer_instance

instance moduleHomFunctor_linear (P : Bimod B A) : (moduleHomFunctor P).Linear R := by
  unfold moduleHomFunctor
  infer_instance

instance moduleHomFunctor_commShift (P : Bimod B A) : (moduleHomFunctor P).CommShift ℤ := by
  unfold moduleHomFunctor
  infer_instance

instance moduleHomFunctor_triangulated (P : Bimod B A) : (moduleHomFunctor P).IsTriangulated := by
  unfold moduleHomFunctor
  infer_instance

def moduleTensorHomAdjunction (P : Bimod B A) : moduleTensorFunctor P ⊣ moduleHomFunctor P :=
  (((derivedEquivalence A).toAdjunction).comp (derivedBimoduleAdjunction P)).comp
    (derivedEquivalence B).symm.toAdjunction

theorem homModuleMap_quasiIso_of_projective (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    {M N : LeftModule B} (f : M ⟶ N) (hf : IsQuasiIso f) :
    IsQuasiIso ((bimoduleHomModuleFunctor P).map f) := by
  change QuasiIso ((bimoduleHomModuleFunctor P).map f).hom
  rw [bimoduleHomModuleFunctor_map_hom]
  exact moduleHomPostcomp_quasiIso (InternalBimodule.toLeftModule P) hP f hf

theorem homHomotopy_inverts_of_projective (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P)) :
    (homotopyQuasiIsomorphisms B).IsInvertedBy
      (bimoduleHomHomotopy P ⋙ homotopyToDerived A) := by
  rintro ⟨M⟩ ⟨N⟩ f hf
  obtain ⟨f,rfl⟩ := (toModuleHomotopy B).map_surjective f
  apply (NatIso.isIso_map_iff (Functor.isoWhiskerRight
    (bimoduleHomHomotopyFactors P) (homotopyToDerived A)) f).2
  exact (strictToHomotopyDerived_map_isIso_iff A _).2
    (homModuleMap_quasiIso_of_projective P hP f ((toModuleHomotopy_mem_quasiIso_iff B f).1 hf))

theorem derivedHomUnit_isIso_of_projective (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P)) : IsIso (derivedBimoduleHomUnit P) := by
  have h (M : ModuleHomotopyCategory B) : IsIso ((derivedBimoduleHomUnit P).app M) := by
    change IsIso ((bimoduleHomHomotopy P ⋙ homotopyToDerived A).map
      ((injectiveDerivedSectionAdjunction B).unit.app M))
    exact homHomotopy_inverts_of_projective P hP _ (injectiveDerivedSectionUnit_quasiIso B M)
  letI := h
  exact NatIso.isIso_of_isIso_app _

def homProjectiveFactors (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P)) :
    bimoduleHomHomotopy P ⋙ homotopyToDerived A ≅ homotopyToDerived B ⋙ derivedBimoduleHom P := by
  letI := derivedHomUnit_isIso_of_projective P hP
  exact asIso (derivedBimoduleHomUnit P)

def moduleHomFunctorPreIso (P : Bimod B A) :
    toDerived B ⋙ moduleHomFunctor P ≅
      strictToHomotopyDerived B ⋙ (derivedBimoduleHom P ⋙ (derivedEquivalence A).inverse) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedEquivalenceFunctorFactors B) _

/-- With a genuinely K-projective bimodule source, strict Hom computes the
actual derived Hom on every target. The comparison is natural on all modules. -/
def moduleHomProjectiveFactors (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P)) :
    toDerived B ⋙ moduleHomFunctor P ≅ bimoduleHomModuleFunctor P ⋙ toDerived A := by
  let S := toModuleHomotopy B
  let Q := homotopyToDerived B
  let G := derivedBimoduleHom P
  let H := bimoduleHomHomotopy P
  let Q' := homotopyToDerived A
  let I := (derivedEquivalence A).inverse
  let V := bimoduleHomModuleFunctor P
  exact moduleHomFunctorPreIso P ≪≫
    Functor.associator S Q (G ⋙ I) ≪≫
    Functor.isoWhiskerLeft S (Functor.associator Q G I).symm ≪≫
    Functor.isoWhiskerLeft S (Functor.isoWhiskerRight (homProjectiveFactors P hP).symm I) ≪≫
    Functor.isoWhiskerLeft S (Functor.associator H Q' I) ≪≫
    (Functor.associator S H (Q' ⋙ I)).symm ≪≫
    Functor.isoWhiskerRight (bimoduleHomHomotopyFactors P) (Q' ⋙ I) ≪≫
    Functor.associator V (toModuleHomotopy A) (Q' ⋙ I) ≪≫
    Functor.isoWhiskerLeft V (Functor.associator (toModuleHomotopy A) Q' I).symm ≪≫
    Functor.isoWhiskerLeft V (derivedEquivalenceInverseFactors A)

end
end MaoLuKoszulEvaluation
