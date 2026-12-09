import MaoLuTensorShift.TensorCentralShift

namespace MaoLuTensorShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuCentralBimod
open MaoLuBimod MaoLuDerivedPairs MaoLuCoherence MaoLuPicardTransport MaoLuTiltingAction
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

def flatCentralShift (n : ℤ) : FlatBimodule (constantAlgebra (R := k) S,constantAlgebra S) :=
  ⟨centralShift n,centralShift_kFlat n⟩

def modelCentralShift (n : ℤ) : ModelEnd (constantAlgebra (R := k) S) :=
  (toFlatDerived _).obj (flatCentralShift (k := k) (S := S) n)

def modelCentralShiftUnderlyingIso (n : ℤ) :
    modelObjectUnderlying (constantAlgebra (R := k) S) (modelCentralShift n) ≅
      ((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))⟦n⟧ :=
  underlyingModelOfFlatIso (constantAlgebra S) (flatCentralShift n) ≪≫
    (toDerived (constantAlgebra S)).mapIso (centralLeftIso (shiftedRegular n)) ≪≫
      ((toDerived (constantAlgebra S)).commShiftIso n).app (regularModule (constantAlgebra S))

def modelTensorCentralShiftUnderlyingIso (M : ModelEnd (constantAlgebra (R := k) S)) (n : ℤ) :
    modelObjectUnderlying (constantAlgebra S)
        (((explicitCurriedTensor (constantAlgebra S) (constantAlgebra S) (constantAlgebra S)).obj M).obj (modelCentralShift n)) ≅
      (modelObjectUnderlying (constantAlgebra S) M)⟦n⟧ := by
  rcases M with ⟨⟨M⟩⟩
  let A := constantAlgebra (R := k) S
  let Q := toDerived A
  let F := derivedForgetRightAction A A
  let T := MaoLuDerivedPairs.derivedTensor A A A
  let qM := (flatBimoduleDerivedFactors (A,A)).app M
  let qN := (flatBimoduleDerivedFactors (A,A)).app (flatCentralShift (k := k) (S := S) n)
  exact F.mapIso
    (flatModelTensorActualIso A A A ((toFlatDerived (A,A)).obj M) (modelCentralShift n) ≪≫
      T.mapIso (qM.prod qN) ≪≫
        derivedCrossTensorOfLeftFlatIso A A A M.obj (centralShift n) (centralShift_kFlat n).1) ≪≫
    (derivedForgetRightActionFactors A A).app (M.obj.tensorBimod (centralShift n)) ≪≫
      Q.mapIso (tensorCentralShiftModuleIso M.obj n) ≪≫
        (Q.commShiftIso n).app ((forgetRightAction A A).obj M.obj) ≪≫
          (shiftFunctor (Derived A) n).mapIso (underlyingModelOfFlatIso A M).symm

def modelCentralShiftRegularModuleIso (n : ℤ) :
    (flatModelModuleEquivalence (constantAlgebra (R := k) S)).functor.obj
      (((explicitCurriedTensor (constantAlgebra S) (constantAlgebra S) (baseAlgebra k)).obj (modelCentralShift n)).obj
        (modelRegularObject (constantAlgebra S))) ≅
      ((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))⟦n⟧ :=
  modelTensorRegularModuleIso (constantAlgebra S) (modelCentralShift n) ≪≫modelCentralShiftUnderlyingIso n

end
end MaoLuTensorShift
