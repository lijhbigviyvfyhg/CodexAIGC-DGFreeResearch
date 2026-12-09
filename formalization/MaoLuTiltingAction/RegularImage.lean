import MaoLuTiltingAction.TensorBaseComputation
import MaoLuTiltingAction.DPicAction

namespace MaoLuTiltingAction
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDerivedPairs MaoLuCoherence MaoLuPicardTransport
noncomputable section
variable {k : Type} [Field k]

def flatModelTensorActualIso (A B C : DGAlgebra.Algebra k)
    (M : FlatDerivedBimodule (A,B)) (N : FlatDerivedBimodule (B,C)) :
    (flatBimoduleDerivedEquivalence (A,C)).functor.obj (((explicitCurriedTensor A B C).obj M).obj N) ≅
      (MaoLuDerivedPairs.derivedTensor A B C).obj
        ((flatBimoduleDerivedEquivalence (A,B)).functor.obj M,
          (flatBimoduleDerivedEquivalence (B,C)).functor.obj N) :=
  (flatBimoduleDerivedEquivalence (A,C)).functor.mapIso ((priorTensorComparison A B C).app (M,N)) ≪≫
    (flatBimoduleDerivedEquivalence (A,C)).functor.mapIso
      ((MaoLuDerivedPairs.derivedFlatTensor A B C).mapIso
        (((flatBimoduleDerivedEquivalence (A,B)).unitIso.app M).prod
          ((flatBimoduleDerivedEquivalence (B,C)).unitIso.app N)))

def modelRegularObject (A : DGAlgebra.Algebra k) : FlatDerivedBimodule (A,baseAlgebra k) :=
  (flatBimoduleDerivedEquivalence (A,baseAlgebra k)).inverse.obj
    ((toDerivedBimodule A (baseAlgebra k)).obj (baseGraph A))

def modelRegularModuleIso (A : DGAlgebra.Algebra k) :
    (flatModelModuleEquivalence A).functor.obj (modelRegularObject A) ≅ (toDerived A).obj (regularModule A) :=
  (derivedBaseBimoduleEquivalence A).functor.mapIso
    ((flatBimoduleDerivedEquivalence (A,baseAlgebra k)).counitIso.app
      ((toDerivedBimodule A (baseAlgebra k)).obj (baseGraph A))) ≪≫
    (derivedBaseBimoduleFactors A).app (baseGraph A) ≪≫
      (toDerived A).mapIso (baseGraphModuleIso A)

def modelObjectUnderlying (A : DGAlgebra.Algebra k) (M : ModelEnd A) : Derived A :=
  (derivedForgetRightAction A A).obj ((flatBimoduleDerivedEquivalence (A,A)).functor.obj M)

def underlyingModelOfFlatIso (A : DGAlgebra.Algebra k) (M : MaoLuDerivedPairs.FlatBimodule (A,A)) :
    modelObjectUnderlying A ((toFlatDerived (A,A)).obj M) ≅
      (toDerived A).obj ((forgetRightAction A A).obj M.obj) :=
  (derivedForgetRightAction A A).mapIso ((flatBimoduleDerivedFactors (A,A)).app M) ≪≫
    (derivedForgetRightActionFactors A A).app M.obj

def modelTensorRegularModuleIso (A : DGAlgebra.Algebra k) (M : ModelEnd A) :
    (flatModelModuleEquivalence A).functor.obj
      (((explicitCurriedTensor A A (baseAlgebra k)).obj M).obj (modelRegularObject A)) ≅
      modelObjectUnderlying A M := by
  rcases M with ⟨⟨M⟩⟩
  let qM := (flatBimoduleDerivedFactors (A,A)).app M
  let qG := (flatBimoduleDerivedEquivalence (A,baseAlgebra k)).counitIso.app
    ((toDerivedBimodule A (baseAlgebra k)).obj (baseGraph A))
  exact (derivedBaseBimoduleEquivalence A).functor.mapIso
      (flatModelTensorActualIso A A (baseAlgebra k) ((toFlatDerived (A,A)).obj M) (modelRegularObject A) ≪≫
        (MaoLuDerivedPairs.derivedTensor A A (baseAlgebra k)).mapIso (qM.prod qG)) ≪≫
    derivedTensorBaseModuleIso A M.obj ≪≫ (underlyingModelOfFlatIso A M).symm

def moduleTensorRegularIso (A : DGAlgebra.Algebra k) (M N : ModelEnd A)
    (e : ((explicitCurriedTensor A A A).obj M).obj N ≅ (toFlatDerived (A,A)).obj (flatUnit A))
    (f : ((explicitCurriedTensor A A A).obj N).obj M ≅ (toFlatDerived (A,A)).obj (flatUnit A)) :
    (derivedModuleTensorEquivalence A M N e f).functor.obj ((toDerived A).obj (regularModule A)) ≅
      modelObjectUnderlying A M :=
  (derivedModuleTensorEquivalence A M N e f).functor.mapIso (modelRegularModuleIso A).symm ≪≫
    (derivedModuleTensorFactors A M N e f).app (modelRegularObject A) ≪≫
      modelTensorRegularModuleIso A M

def dpicModuleRegularIso (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A) :
    (dpicModuleEquivalence A x).functor.obj ((toDerived A).obj (regularModule A)) ≅
      modelObjectUnderlying A (dpicModelObject A x) :=
  moduleTensorRegularIso A (dpicModelObject A x) (dpicModelInverse A x)
    (dpicModelRightInverseIso A x) (dpicModelLeftInverseIso A x)

end
end MaoLuTiltingAction
