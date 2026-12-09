import MaoLuTensorAction.KernelComparison

namespace MaoLuTensorAction
open CategoryTheory DGAlgebra MaoLuTiltingAction
noncomputable section
universe u
variable {k : Type u} [Field k] (A : DGAlgebra.Algebra k)

def dpicModuleFunctorIsoModel (x : MaoLuDerivedTensor.DPic A) :
    (dpicModuleEquivalence A x).functor ≅ modelTensorFunctor (dpicModelObject A x) := Iso.refl _

instance dpicModuleFunctor_additive (x : MaoLuDerivedTensor.DPic A) :
    (dpicModuleEquivalence A x).functor.Additive :=
  Functor.additive_of_iso (dpicModuleFunctorIsoModel A x).symm

instance dpicModuleFunctor_linear (x : MaoLuDerivedTensor.DPic A) :
    (dpicModuleEquivalence A x).functor.Linear k :=
  Functor.linear_of_iso (R := k) (dpicModuleFunctorIsoModel A x).symm

instance dpicModuleFunctor_commShift (x : MaoLuDerivedTensor.DPic A) :
    (dpicModuleEquivalence A x).functor.CommShift ℤ :=
  Functor.CommShift.ofIso (dpicModuleFunctorIsoModel A x).symm ℤ

instance dpicModuleFunctorIsoModel_inv_commShift (x : MaoLuDerivedTensor.DPic A) :
    NatTrans.CommShift (dpicModuleFunctorIsoModel A x).symm.hom ℤ :=
  Functor.CommShift.ofIso_compatibility (dpicModuleFunctorIsoModel A x).symm ℤ

instance dpicModuleFunctor_triangulated (x : MaoLuDerivedTensor.DPic A) :
    (dpicModuleEquivalence A x).functor.IsTriangulated :=
  Functor.isTriangulated_of_iso (dpicModuleFunctorIsoModel A x).symm

instance dpicModuleInverse_commShift (x : MaoLuDerivedTensor.DPic A) :
    (dpicModuleEquivalence A x).inverse.CommShift ℤ :=
  (dpicModuleEquivalence A x).commShiftInverse ℤ

instance dpicModuleEquivalence_commShift (x : MaoLuDerivedTensor.DPic A) :
    (dpicModuleEquivalence A x).CommShift ℤ :=
  (dpicModuleEquivalence A x).commShift_of_functor ℤ

instance dpicModuleEquivalence_triangulated (x : MaoLuDerivedTensor.DPic A) :
    (dpicModuleEquivalence A x).IsTriangulated :=
  CategoryTheory.Equivalence.IsTriangulated.mk' _ inferInstance

end
end MaoLuTensorAction
