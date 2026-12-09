import MaoLuKoszulGenerators.RightActionUnit
import MaoLuKoszulFunctors.InjectiveHomModels
import MaoLuKoszulAdjunction.StrictAdjunction

namespace MaoLuKoszulGenerators
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuKoszulBidual MaoLuKoszulAdjunction
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem counterUnit_regular_quasiIso (M : Bimod A B)
    (hρ : IsQuasiIso (rightActionUnit M)) : IsQuasiIso (counterUnit M (regularModule (opposite B))) := by
  let f := homOpPrecomp M (strictReverseRegularIso M).inv
  letI : IsIso f := inferInstanceAs
    (IsIso ((homOpContravariant M).map (strictReverseRegularIso M).inv.op))
  have hmap := (toDerived_map_isIso_iff (opposite B) (rightActionUnit M)).2 hρ
  change IsIso ((toDerived (opposite B)).map (counterUnit M (regularModule (opposite B)) ≫ f)) at hmap
  rw [Functor.map_comp] at hmap
  letI := hmap
  exact (toDerived_map_isIso_iff (opposite B) _).1
    (IsIso.of_isIso_comp_right ((toDerived (opposite B)).map (counterUnit M (regularModule (opposite B))))
      ((toDerived (opposite B)).map f))

theorem strictReverseHom_quasiIso (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M)))
    {L L' : LeftModule (opposite B)} (f : L ⟶ L') (hf : IsQuasiIso f) :
    IsQuasiIso ((strictReverseHomFunctor M).map f.op) :=
  homOpPrecomp_quasiIso (oppositeBimodule M) hM f hf

/-- The actual adjunction triangle identity and the actual opposite-target
K-injectivity turn right-action formality into the canonical left-module bidual unit. -/
theorem bidualEvaluation_left_quasiIso (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M)))
    (hρ : IsQuasiIso (rightActionUnit M)) : IsQuasiIso (bidualEvaluation M (leftUnderlying M)) := by
  let L := regularModule (opposite B)
  let N := (strictReverseHomFunctor M).obj (Opposite.op L)
  let g := (strictReverseHomFunctor M).map (counterUnit M L).op
  have hg : IsQuasiIso g := strictReverseHom_quasiIso M hM _ (counterUnit_regular_quasiIso M hρ)
  letI : IsIso ((toDerived A).map g) := (toDerived_map_isIso_iff A _).2 hg
  have ht := (strictHomAdjunction M).right_triangle_components (Opposite.op L)
  have hmap : (toDerived A).map (bidualEvaluation M N) ≫ (toDerived A).map g = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg (toDerived A).map ht).trans ((toDerived A).map_id N)
  haveI : IsIso ((toDerived A).map (bidualEvaluation M N) ≫ (toDerived A).map g) := by
    rw [hmap]
    infer_instance
  have hN : IsIso ((toDerived A).map (bidualEvaluation M N)) :=
    IsIso.of_isIso_comp_right ((toDerived A).map (bidualEvaluation M N)) ((toDerived A).map g)
  have hP : IsIso ((toDerived A).map (bidualEvaluation M (leftUnderlying M))) :=
    (NatTrans.isIso_app_iff_of_iso
      (Functor.whiskerRight (strictHomAdjunction M).unit (toDerived A)) (strictReverseRegularIso M)).1 hN
  exact (toDerived_map_isIso_iff A _).1 hP

end
end MaoLuKoszulGenerators
