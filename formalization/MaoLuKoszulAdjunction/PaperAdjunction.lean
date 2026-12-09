import MaoLuKoszulAdjunction.RestrictionComparison
import MaoLuKoszulAdjunction.KInjectiveImages
import MaoLuKoszulFunctors.PaperInjectiveTargets

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
open MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuKoszulBimodules
noncomputable section

def koszulDerivedHomAdjunction1 (k : Type) [Field k] :
    (koszulHomFunctor1 k).rightOp ⊣ koszulReverseHomFunctor1 k :=
  (existingDerivedHomAdjunction (koszulBimodule1 k)).comp
    (constantOppositeDerived (k := k) (E := Truncated k 3)).op.toAdjunction

def koszulDerivedHomAdjunction2 (k : Type) [Field k] :
    (koszulHomFunctor2 k).rightOp ⊣ koszulReverseHomFunctor2 k :=
  (existingDerivedHomAdjunction (koszulBimodule2 k)).comp
    (constantOppositeDerived (k := k) (E := Truncated k 4)).op.toAdjunction

def koszulDerivedBidualUnit1 (k : Type) [Field k] := (koszulDerivedHomAdjunction1 k).unit
def koszulDerivedBidualUnit2 (k : Type) [Field k] := (koszulDerivedHomAdjunction2 k).unit
def koszulDerivedBidualCounit1 (k : Type) [Field k] := (koszulDerivedHomAdjunction1 k).counit
def koszulDerivedBidualCounit2 (k : Type) [Field k] := (koszulDerivedHomAdjunction2 k).counit

theorem koszulProjectiveHomImage1_isKInjective (k : Type) [Field k]
    (N : LeftModule (dgAlgebra (data1 k))) (hN : IsKProjective N) :
    IsKInjective (homOpGradedAction (koszulBimodule1 k) N).toModule :=
  homOpProjective_isKInjective _ (koszulOppositeTarget1_isKInjective k) N hN

theorem koszulProjectiveHomImage2_isKInjective (k : Type) [Field k]
    (N : LeftModule (dgAlgebra (data2 k))) (hN : IsKProjective N) :
    IsKInjective (homOpGradedAction (koszulBimodule2 k) N).toModule :=
  homOpProjective_isKInjective _ (koszulOppositeTarget2_isKInjective k) N hN

end
end MaoLuKoszulAdjunction
