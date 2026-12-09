import MaoLuKoszulPerfect.BidualDGTransformation
import MaoLuKoszulPerfect.DGTransformationHomotopy
import MaoLuKoszulPerfect.IsoComponents
import MaoLuFiniteCells.FiniteCellProperty
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}
  [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def dgDerivedFunctor (F : ModuleDGFunctor A) :
    ModuleHomotopyCategory A ⥤ DerivedCategory (ModuleCat R) :=
  F.toHomotopy ⋙ DerivedCategory.Qh

instance dgDerivedFunctor_additive (F : ModuleDGFunctor A) : (dgDerivedFunctor F).Additive :=
  inferInstanceAs (F.toHomotopy ⋙ DerivedCategory.Qh).Additive

instance dgDerivedFunctor_commShift (F : ModuleDGFunctor A) : (dgDerivedFunctor F).CommShift ℤ :=
  inferInstanceAs ((F.toHomotopy ⋙ DerivedCategory.Qh).CommShift ℤ)

instance dgDerivedFunctor_triangulated (F : ModuleDGFunctor A) : (dgDerivedFunctor F).IsTriangulated :=
  inferInstanceAs (F.toHomotopy ⋙ DerivedCategory.Qh).IsTriangulated

def evaluationToDerived (M : Bimod A B) :
    dgDerivedFunctor (underlyingDGFunctor A) ⟶ dgDerivedFunctor (doubleHomDGFunctor M) :=
  Functor.whiskerRight (bidualDGTransformation M).toHomotopy DerivedCategory.Qh

instance evaluationToDerived_commShift (M : Bimod A B) :
    NatTrans.CommShift (evaluationToDerived M) ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (Functor.whiskerRight (bidualDGTransformation M).toHomotopy DerivedCategory.Qh) ℤ)

def unitHomotopyProperty (M : Bimod A B) : ObjectProperty (ModuleHomotopyCategory A) :=
  componentIsoProperty (evaluationToDerived M)

instance unitHomotopyProperty_isoClosed (M : Bimod A B) :
    (unitHomotopyProperty M).IsClosedUnderIsomorphisms :=
  inferInstanceAs (componentIsoProperty (evaluationToDerived M)).IsClosedUnderIsomorphisms

instance unitHomotopyProperty_triangulated (M : Bimod A B) :
    (unitHomotopyProperty M).IsTriangulated :=
  inferInstanceAs (componentIsoProperty (evaluationToDerived M)).IsTriangulated

/-- This triangulated property is exactly quasi-isomorphism of the actual
canonical evaluation, detected on the genuine underlying Hom complex. -/
theorem unitHomotopyProperty_iff (M : Bimod A B) (N : LeftModule A) :
    unitHomotopyProperty M ((toModuleHomotopy A).obj N) ↔ IsQuasiIso (bidualEvaluation M N) := by
  change IsIso ((DerivedCategory.Qh (C := ModuleCat R)).map
    ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map (bidualEvaluation M N).hom)) ↔
      QuasiIso (bidualEvaluation M N).hom
  rw [DerivedCategory.isIso_Qh_map_iff,HomotopyCategory.quotient_map_mem_quasiIso_iff]
  rfl

theorem unitHomotopy_finiteCell (M : Bimod A B)
    (hM : IsQuasiIso (bidualEvaluation M (regularModule A)))
    {N : ModuleHomotopyCategory A}
    (hN : MaoLuFiniteCells.FiniteCell ((toModuleHomotopy A).obj (regularModule A)) N) :
    unitHomotopyProperty M N :=
  hN (unitHomotopyProperty M) inferInstance inferInstance
    ((unitHomotopyProperty_iff M (regularModule A)).2 hM)

end
end MaoLuKoszulPerfect
