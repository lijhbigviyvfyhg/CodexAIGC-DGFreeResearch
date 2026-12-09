import MaoLuTensorAction.FlatComputation

namespace MaoLuTensorAction
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDerivedPairs MaoLuCoherence MaoLuTiltingAction
noncomputable section
universe u
variable {k : Type u} [Field k] {A B : DGAlgebra.Algebra k}

/-- Both sides compute the actual balanced tensor on flat inputs. The proven
localization property then compares the functors on the entire derived category. -/
def strictFlatModelTensorComparison (P : FlatBimodule (A,B)) :
    modelTensorFunctor ((toFlatDerived (A,B)).obj P) ≅ moduleTensorFunctor P.obj :=
  Localization.liftNatIso (flatModuleInput B) (flatQuasiIsomorphisms (B,baseAlgebra k))
    _ _ _ _ (strictModelTensorFlatInputIso P ≪≫ (moduleTensorFunctorFlatInputIso P.obj).symm)

def modelTensorParameterIso {M N : FlatDerivedBimodule (A,B)} (e : M ≅ N) :
    modelTensorFunctor M ≅ modelTensorFunctor N :=
  Functor.isoWhiskerLeft (flatModelModuleEquivalence B).inverse
    (Functor.isoWhiskerRight ((explicitCurriedTensor A B (baseAlgebra k)).mapIso e)
      (flatModelModuleEquivalence A).functor)

def modelTensorKernelComparison (M : FlatDerivedBimodule (A,B)) :
    modelTensorFunctor M ≅
      (kernelTensorFamily A B).obj ((flatBimoduleDerivedEquivalence (A,B)).functor.obj M) := by
  let Q := toFlatDerived (A,B)
  letI : Q.IsLocalization (flatQuasiIsomorphisms (A,B)) :=
    MaoLuDerivedPairs.toFlatDerived_localization (A,B)
  letI : Q.EssSurj := Localization.essSurj Q (flatQuasiIsomorphisms (A,B))
  let P := Q.objPreimage M
  let eM : Q.obj P ≅ M := Q.objObjPreimageIso M
  let eP : (toDerivedBimodule A B).obj P.obj ≅
      (flatBimoduleDerivedEquivalence (A,B)).functor.obj M :=
    ((flatBimoduleDerivedFactors (A,B)).app P).symm ≪≫
      (flatBimoduleDerivedEquivalence (A,B)).functor.mapIso eM
  exact modelTensorParameterIso eM.symm ≪≫ strictFlatModelTensorComparison P ≪≫
    ((kernelTensorFamilyFactors A B).app P.obj).symm ≪≫ (kernelTensorFamily A B).mapIso eP

instance modelTensorFunctor_additive (M : FlatDerivedBimodule (A,B)) :
    (modelTensorFunctor M).Additive :=
  Functor.additive_of_iso (modelTensorKernelComparison M).symm

instance modelTensorFunctor_linear (M : FlatDerivedBimodule (A,B)) :
    (modelTensorFunctor M).Linear k :=
  Functor.linear_of_iso (R := k) (modelTensorKernelComparison M).symm

instance modelTensorFunctor_commShift (M : FlatDerivedBimodule (A,B)) :
    (modelTensorFunctor M).CommShift ℤ :=
  Functor.CommShift.ofIso (modelTensorKernelComparison M).symm ℤ

instance modelTensorKernelComparison_inv_commShift (M : FlatDerivedBimodule (A,B)) :
    NatTrans.CommShift (modelTensorKernelComparison M).symm.hom ℤ :=
  Functor.CommShift.ofIso_compatibility (modelTensorKernelComparison M).symm ℤ

instance modelTensorFunctor_triangulated (M : FlatDerivedBimodule (A,B)) :
    (modelTensorFunctor M).IsTriangulated :=
  Functor.isTriangulated_of_iso (modelTensorKernelComparison M).symm

end
end MaoLuTensorAction
