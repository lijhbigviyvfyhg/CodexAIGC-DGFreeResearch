import MaoLuTensorShift.ModelCentralShift

namespace MaoLuTensorShift
open CategoryTheory DGAlgebra MaoLuKoszulDual MaoLuCentralBimod MaoLuBimod
open MaoLuDerivedPairs MaoLuCoherence MaoLuPicardTransport MaoLuTiltingAction
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

def tensorEquivalenceRegularShiftIso (M N : ModelEnd (constantAlgebra (R := k) S))
    (e : ((explicitCurriedTensor (constantAlgebra S) (constantAlgebra S) (constantAlgebra S)).obj M).obj N≅
      (toFlatDerived _).obj (flatUnit (constantAlgebra S)))
    (f : ((explicitCurriedTensor (constantAlgebra S) (constantAlgebra S) (constantAlgebra S)).obj N).obj M≅
      (toFlatDerived _).obj (flatUnit (constantAlgebra S))) (n : ℤ) :
    (derivedModuleTensorEquivalence (constantAlgebra S) M N e f).functor.obj
        (((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))⟦n⟧) ≅
      (modelObjectUnderlying (constantAlgebra S) M)⟦n⟧ := by
  let A := constantAlgebra (R := k) S
  let B := modelRegularObject A
  let U := modelCentralShift (k := k) (S := S) n
  let V := ((explicitCurriedTensor A A (baseAlgebra k)).obj U).obj B
  exact (derivedModuleTensorEquivalence A M N e f).functor.mapIso (modelCentralShiftRegularModuleIso n).symm ≪≫
    (derivedModuleTensorFactors A M N e f).app V ≪≫
      (flatModelModuleEquivalence A).functor.mapIso (tensorAssociator M U B).symm ≪≫
        modelTensorRegularModuleIso A (((explicitCurriedTensor A A A).obj M).obj U) ≪≫
          modelTensorCentralShiftUnderlyingIso M n

def dpicModuleRegularShiftIso (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := k) S)) (n : ℤ) :
    (dpicModuleEquivalence (constantAlgebra S) x).functor.obj
        (((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))⟦n⟧) ≅
      (modelObjectUnderlying (constantAlgebra S) (dpicModelObject (constantAlgebra S) x))⟦n⟧ :=
  tensorEquivalenceRegularShiftIso _ _ (dpicModelRightInverseIso _ x) (dpicModelLeftInverseIso _ x) n

end
end MaoLuTensorShift
