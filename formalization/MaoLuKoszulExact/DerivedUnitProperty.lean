import MaoLuKoszulPerfect.UnitDerivedFiniteCell

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuKoszulBidual MaoLuKoszulAdjunction MaoLuKoszulPerfect
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}
  [HasDerivedCategory.{v} (ModuleCat.{u} R)]

/-- This property names the actual derived adjunction unit, with no chosen
objectwise double-duality replacement. -/
def derivedUnitIsoProperty (M : Bimod A B) : ObjectProperty (Derived A) :=
  fun X => IsIso ((derivedHomAdjunction M).unit.app X)

set_option maxHeartbeats 1200000 in
theorem derivedUnitIsoProperty_iff (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M))) (X : Derived A) :
    derivedUnitIsoProperty M X ↔ unitProjectiveProperty M X := by
  constructor
  · intro hX
    let middle := (homotopyToStrictDerived A).map
      ((homotopyHomAdjunction M).unit.app ((projectiveDerivedEmbedding A).obj X))
    let last := (homotopyToStrictDerived A).map ((reverseHomotopyFunctor M).map
      ((projectiveEmbeddingAdjunction (opposite B)).counit.app
        ((homOpHomotopyFunctor M).obj (Opposite.op ((projectiveDerivedEmbedding A).obj X)))).op)
    letI : IsIso last := (homotopyToStrictDerived_map_isIso_iff A _).2
      (reverseHomotopyFunctor_quasiIso M hM _ (projectiveEmbedding_counit_quasiIso (opposite B) _))
    letI : IsIso ((projectiveEmbeddingAdjunction A).unit.app X ≫ middle ≫ last) := by
      change IsIso ((projectiveEmbeddingAdjunction A).unit.app X ≫
        (homotopyToStrictDerived A).map ((homotopyHomAdjunction M).unit.app
          ((projectiveDerivedEmbedding A).obj X)) ≫ _)
      rw [← derivedHomAdjunction_unit_factor]
      exact hX
    letI : IsIso (middle ≫ last) := IsIso.of_isIso_comp_left ((projectiveEmbeddingAdjunction A).unit.app X) (middle ≫ last)
    have hm : IsIso middle := IsIso.of_isIso_comp_right middle last
    let N := ((projectiveDerivedEmbedding A).obj X).as
    apply (unitHomotopyProperty_iff M N).2
    apply (toModuleHomotopy_mem_quasiIso_iff A (bidualEvaluation M N)).1
    exact (homotopyToStrictDerived_map_isIso_iff A _).1 hm
  · exact derivedUnit_isIso_of_projectiveProperty M hM X

theorem derivedUnitIsoProperty_triangulated (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M))) :
    (derivedUnitIsoProperty M).IsTriangulated := by
  have he : derivedUnitIsoProperty M = unitProjectiveProperty M :=
    funext (fun X => propext (derivedUnitIsoProperty_iff M hM X))
  rw [he]
  infer_instance

theorem derivedUnitIsoProperty_isoClosed (M : Bimod A B) :
    (derivedUnitIsoProperty M).IsClosedUnderIsomorphisms where
  of_iso e hX := (NatTrans.isIso_app_iff_of_iso (derivedHomAdjunction M).unit e).1 hX

theorem derivedUnit_finiteCellFromGenerator (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M))) (G : Derived A)
    (hG : IsIso ((derivedHomAdjunction M).unit.app G)) {X : Derived A}
    (hX : MaoLuFiniteCells.FiniteCell G X) :
    IsIso ((derivedHomAdjunction M).unit.app X) :=
  hX (derivedUnitIsoProperty M) (derivedUnitIsoProperty_isoClosed M)
    (derivedUnitIsoProperty_triangulated M hM) hG

end
end MaoLuKoszulExact

