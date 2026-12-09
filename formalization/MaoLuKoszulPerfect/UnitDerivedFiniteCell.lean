import MaoLuKoszulPerfect.UnitHomotopyProperty
import MaoLuKoszulPerfect.ProjectiveEmbeddingExact
import MaoLuKoszulAdjunction.ProjectiveGeneratorUnits
import MaoLuFiniteCells.ExactProperty

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual MaoLuKoszulAdjunction
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}
  [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def unitProjectiveProperty (M : Bimod A B) : ObjectProperty (Derived A) :=
  (unitHomotopyProperty M).inverseImage (projectiveDerivedEmbedding A)

instance unitProjectiveProperty_isoClosed (M : Bimod A B) :
    (unitProjectiveProperty M).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((unitHomotopyProperty M).inverseImage (projectiveDerivedEmbedding A)).IsClosedUnderIsomorphisms

instance unitProjectiveProperty_triangulated (M : Bimod A B) :
    (unitProjectiveProperty M).IsTriangulated :=
  MaoLuFiniteCells.exactInverseImage_triangulated (projectiveDerivedEmbedding A) (unitHomotopyProperty M)

theorem unitProjective_finiteCell (M : Bimod A B)
    (hM : IsQuasiIso (bidualEvaluation M (regularModule A))) {X : Derived A}
    (hX : MaoLuFiniteCells.FiniteCell ((toDerived A).obj (regularModule A)) X) :
    unitProjectiveProperty M X :=
  hX (unitProjectiveProperty M) inferInstance inferInstance
    ((unitHomotopyProperty M).prop_of_iso
      (projectiveDerivedEmbeddingOnProjective (regularModule A) (isKProjective_regularModule A)).symm
      ((unitHomotopyProperty_iff M (regularModule A)).2 hM))

def derivedProjectiveObjectIso (X : Derived A) :
    X ≅ (toDerived A).obj ((projectiveDerivedEmbedding A).obj X).as :=
  asIso ((projectiveEmbeddingAdjunction A).unit.app X) ≪≫
    (derivedEquivalenceInverseFactors A).app ((projectiveDerivedEmbedding A).obj X).as

theorem derivedUnit_isIso_of_projectiveProperty (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M)))
    (X : Derived A) (hX : unitProjectiveProperty M X) :
    IsIso ((derivedHomAdjunction M).unit.app X) := by
  let N := ((projectiveDerivedEmbedding A).obj X).as
  have hN : IsKProjective N := (isKProjective_iff N).2
    ((kProjectiveStrictDerivedEquivalenceAll A).inverse.obj X).property
  have hη : IsQuasiIso (bidualEvaluation M N) := (unitHomotopyProperty_iff M N).1 hX
  exact (NatTrans.isIso_app_iff_of_iso (derivedHomAdjunction M).unit (derivedProjectiveObjectIso X)).2
    (derivedHomUnitOnProjective_isIso M hM N hN hη)

theorem derivedUnit_finiteCell (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M)))
    (hη : IsQuasiIso (bidualEvaluation M (regularModule A))) {X : Derived A}
    (hX : MaoLuFiniteCells.FiniteCell ((toDerived A).obj (regularModule A)) X) :
    IsIso ((derivedHomAdjunction M).unit.app X) :=
  derivedUnit_isIso_of_projectiveProperty M hM X (unitProjective_finiteCell M hη hX)

end
end MaoLuKoszulPerfect
