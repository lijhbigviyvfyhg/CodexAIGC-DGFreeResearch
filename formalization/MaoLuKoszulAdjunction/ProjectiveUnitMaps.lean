import MaoLuKoszulAdjunction.ProjectiveEmbedding
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] (A : DGAlgebra.Algebra R)

instance projectiveDerivedEmbedding_full : (projectiveDerivedEmbedding A).Full :=
  inferInstanceAs ((kProjectiveStrictDerivedEquivalenceAll A).inverse ⋙ (homotopyKProjective A).ι).Full

instance projectiveDerivedEmbedding_faithful : (projectiveDerivedEmbedding A).Faithful :=
  inferInstanceAs ((kProjectiveStrictDerivedEquivalenceAll A).inverse ⋙ (homotopyKProjective A).ι).Faithful

theorem projectiveEmbedding_unit_isIso (X : Derived A) :
    IsIso ((projectiveEmbeddingAdjunction A).unit.app X) := by
  infer_instance

theorem projectiveEmbedding_counit_localized_isIso (N : ModuleHomotopyCategory A) :
    IsIso ((homotopyToStrictDerived A).map ((projectiveEmbeddingAdjunction A).counit.app N)) := by
  have he : (homotopyToStrictDerived A).map ((projectiveEmbeddingAdjunction A).counit.app N) =
      inv ((projectiveEmbeddingAdjunction A).unit.app ((homotopyToStrictDerived A).obj N)) := by
    apply (cancel_epi ((projectiveEmbeddingAdjunction A).unit.app
      ((homotopyToStrictDerived A).obj N))).1
    rw [(projectiveEmbeddingAdjunction A).right_triangle_components,IsIso.hom_inv_id]
    rfl
  rw [he]
  infer_instance

theorem homotopyToStrictDerived_map_isIso_iff {N N' : ModuleHomotopyCategory A} (f : N ⟶ N') :
    IsIso ((homotopyToStrictDerived A).map f) ↔ homotopyQuasiIsomorphisms A f := by
  constructor
  · intro hf
    letI : IsIso ((derivedEquivalence A).inverse.map ((homotopyToDerived A).map f)) := hf
    letI : IsIso ((homotopyToDerived A).map f) :=
      isIso_of_reflects_iso ((homotopyToDerived A).map f) (derivedEquivalence A).inverse
    exact (homotopyToDerived_map_isIso_iff A f).1 inferInstance
  · intro hf
    letI := (homotopyToDerived_map_isIso_iff A f).2 hf
    change IsIso ((derivedEquivalence A).inverse.map ((homotopyToDerived A).map f))
    infer_instance

theorem projectiveEmbedding_counit_quasiIso (N : ModuleHomotopyCategory A) :
    homotopyQuasiIsomorphisms A ((projectiveEmbeddingAdjunction A).counit.app N) :=
  (homotopyToStrictDerived_map_isIso_iff A _).1 (projectiveEmbedding_counit_localized_isIso A N)

end
end MaoLuKoszulAdjunction
