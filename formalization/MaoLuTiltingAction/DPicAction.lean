import MaoLuTiltingAction.UnitRepresentatives

namespace MaoLuTiltingAction
open CategoryTheory DGAlgebra MaoLuDerivedPairs MaoLuCoherence MaoLuPicardTransport
noncomputable section
universe u
variable {k : Type u} [Field k] (A : DGAlgebra.Algebra k)

def dpicModelUnit (x : MaoLuDerivedTensor.DPic A) : ModelDPic A := (modelPicardToActual A).symm x

def dpicModelObject (x : MaoLuDerivedTensor.DPic A) : ModelEnd A := (dpicModelUnit A x).val.out
def dpicModelInverse (x : MaoLuDerivedTensor.DPic A) : ModelEnd A := (dpicModelUnit A x).inv.out

def dpicModelRightInverseIso (x : MaoLuDerivedTensor.DPic A) :
    ((explicitCurriedTensor A A A).obj (dpicModelObject A x)).obj (dpicModelInverse A x) ≅
      (toFlatDerived (A,A)).obj (flatUnit A) := unitRightInverseIso (dpicModelUnit A x)

def dpicModelLeftInverseIso (x : MaoLuDerivedTensor.DPic A) :
    ((explicitCurriedTensor A A A).obj (dpicModelInverse A x)).obj (dpicModelObject A x) ≅
      (toFlatDerived (A,A)).obj (flatUnit A) := unitLeftInverseIso (dpicModelUnit A x)

def dpicModuleEquivalence (x : MaoLuDerivedTensor.DPic A) : Derived A ≌ Derived A :=
  derivedModuleTensorEquivalence A (dpicModelObject A x) (dpicModelInverse A x)
    (dpicModelRightInverseIso A x) (dpicModelLeftInverseIso A x)

theorem dpicModelObject_class (x : MaoLuDerivedTensor.DPic A) :
    toSkeleton ((flatBimoduleDerivedEquivalence (A,A)).functor.obj (dpicModelObject A x))=x.val := by
  have he := modelPicardToActual_class A (dpicModelUnit A x)
  exact he.symm.trans (congrArg Units.val ((modelPicardToActual A).apply_symm_apply x))

def dpicModuleEquivalenceFactors (x : MaoLuDerivedTensor.DPic A) :
    (flatModelModuleEquivalence A).functor ⋙ (dpicModuleEquivalence A x).functor ≅
      (flatModuleTensorEquivalence A (dpicModelObject A x) (dpicModelInverse A x)
        (dpicModelRightInverseIso A x) (dpicModelLeftInverseIso A x)).functor ⋙
          (flatModelModuleEquivalence A).functor :=
  derivedModuleTensorFactors A (dpicModelObject A x) (dpicModelInverse A x)
    (dpicModelRightInverseIso A x) (dpicModelLeftInverseIso A x)

end
end MaoLuTiltingAction
