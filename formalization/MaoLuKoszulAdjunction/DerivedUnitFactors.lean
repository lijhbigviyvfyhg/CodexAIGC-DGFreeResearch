import MaoLuKoszulAdjunction.DerivedAdjunction
import MaoLuKoszulAdjunction.ProjectiveUnitMaps
import MaoLuKoszulFunctors.InjectiveHomModels

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem reverseHomotopyFunctor_quasiIso (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M)))
    {L L' : ModuleHomotopyCategory (opposite B)} (f : L ⟶ L')
    (hf : homotopyQuasiIsomorphisms (opposite B) f) :
    homotopyQuasiIsomorphisms A ((reverseHomotopyFunctor M).map f.op) := by
  rcases L with ⟨L⟩
  rcases L' with ⟨L'⟩
  obtain ⟨f,rfl⟩ := (toModuleHomotopy (opposite B)).map_surjective f
  rw [reverseHomotopyFunctor_map]
  apply (toModuleHomotopy_mem_quasiIso_iff A _).2
  exact homOpPrecomp_quasiIso (oppositeBimodule M) hM f
    ((toModuleHomotopy_mem_quasiIso_iff (opposite B) f).1 hf)

theorem derivedHomAdjunction_unit_factor (M : Bimod A B) (X : Derived A) :
    (derivedHomAdjunction M).unit.app X =
      (projectiveEmbeddingAdjunction A).unit.app X ≫
        (homotopyToStrictDerived A).map
          ((homotopyHomAdjunction M).unit.app ((projectiveDerivedEmbedding A).obj X)) ≫
        (homotopyToStrictDerived A).map ((reverseHomotopyFunctor M).map
          ((projectiveEmbeddingAdjunction (opposite B)).counit.app
            ((homOpHomotopyFunctor M).obj (Opposite.op ((projectiveDerivedEmbedding A).obj X)))).op) := by
  simp only [derivedHomAdjunction,Adjunction.comp_unit_app,Functor.comp_map,Category.assoc]
  rfl

theorem derivedHomUnit_isIso_of_homotopyUnit (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M))) (X : Derived A)
    (hX : IsIso ((homotopyToStrictDerived A).map
      ((homotopyHomAdjunction M).unit.app ((projectiveDerivedEmbedding A).obj X)))) :
    IsIso ((derivedHomAdjunction M).unit.app X) := by
  letI := hX
  letI : IsIso ((homotopyToStrictDerived A).map ((reverseHomotopyFunctor M).map
      ((projectiveEmbeddingAdjunction (opposite B)).counit.app
        ((homOpHomotopyFunctor M).obj (Opposite.op ((projectiveDerivedEmbedding A).obj X)))).op)) :=
    (homotopyToStrictDerived_map_isIso_iff A _).2
      (reverseHomotopyFunctor_quasiIso M hM _ (projectiveEmbedding_counit_quasiIso (opposite B) _))
  rw [derivedHomAdjunction_unit_factor]
  infer_instance

end
end MaoLuKoszulAdjunction
