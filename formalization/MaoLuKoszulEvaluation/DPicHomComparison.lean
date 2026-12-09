import MaoLuKoszulEvaluation.ModuleHomModels
import Mathlib.CategoryTheory.Adjunction.Unique

namespace MaoLuKoszulEvaluation
open CategoryTheory DGAlgebra MaoLuTensorAction MaoLuBimoduleBidual
open MaoLuTiltingAction MaoLuDerivedPairs
noncomputable section
variable {k : Type} [Field k] (A : DGAlgebra.Algebra k)

def dpicResolvingKernelIso (x : MaoLuDerivedTensor.DPic A) :
    (MaoLuBimod.toDerivedBimodule A A).obj (dpicResolvingRepresentative A x) ≅
      (flatBimoduleDerivedEquivalence (A,A)).functor.obj (dpicModelObject A x) :=
  (toSkeleton_eq_toSkeleton_iff.mp
    ((dpicResolvingRepresentative_class A x).trans (dpicModelObject_class A x).symm)).some

/-- The actual resolving bimodule acts by the already constructed DPic
equivalence. The comparison uses the localization of full bimodules. -/
def dpicResolvingTensorIso (x : MaoLuDerivedTensor.DPic A) :
    moduleTensorFunctor (dpicResolvingRepresentative A x) ≅
      (dpicModuleEquivalence A x).functor :=
  ((kernelTensorFamilyFactors A A).app (dpicResolvingRepresentative A x)).symm ≪≫
    (kernelTensorFamily A A).mapIso (dpicResolvingKernelIso A x) ≪≫
    (modelTensorKernelComparison (dpicModelObject A x)).symm ≪≫
    (dpicModuleFunctorIsoModel A x).symm

/-- The right adjoint is the actual inverse, by uniqueness of right adjoints;
this does not assume that the residue object is fixed. -/
def dpicResolvingHomInverseIso (x : MaoLuDerivedTensor.DPic A) :
    moduleHomFunctor (dpicResolvingRepresentative A x) ≅
      (dpicModuleEquivalence A x).inverse :=
  Adjunction.rightAdjointUniq
    ((moduleTensorHomAdjunction (dpicResolvingRepresentative A x)).ofNatIsoLeft
      (dpicResolvingTensorIso A x))
    (dpicModuleEquivalence A x).toAdjunction

def dpicResolvingStrictHomInverseIso (x : MaoLuDerivedTensor.DPic A) :
    bimoduleHomModuleFunctor (dpicResolvingRepresentative A x) ⋙ toDerived A ≅
      toDerived A ⋙ (dpicModuleEquivalence A x).inverse :=
  (moduleHomProjectiveFactors (dpicResolvingRepresentative A x)
    (dpicResolvingRepresentative_projective A x)).symm ≪≫
    Functor.isoWhiskerLeft (toDerived A) (dpicResolvingHomInverseIso A x)

end
end MaoLuKoszulEvaluation
