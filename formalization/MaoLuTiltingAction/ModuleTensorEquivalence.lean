import MaoLuTiltingAction.Precomposition

namespace MaoLuTiltingAction
open CategoryTheory DGAlgebra MaoLuDerivedPairs MaoLuCoherence MaoLuPicardTransport
noncomputable section
universe u
variable {k : Type u} [Field k]

def flatModuleTensorEquivalence (A : DGAlgebra.Algebra k) (M N : ModelEnd A)
    (e : ((explicitCurriedTensor A A A).obj M).obj N ≅ (toFlatDerived (A,A)).obj (flatUnit A))
    (f : ((explicitCurriedTensor A A A).obj N).obj M ≅ (toFlatDerived (A,A)).obj (flatUnit A)) :
    FlatDerivedBimodule (A,baseAlgebra k) ≌ FlatDerivedBimodule (A,baseAlgebra k) := by
  letI : Bicategory (BimoduleAlgebra k) := derivedBicategory
  exact precompositionEquivalence (T := BimoduleAlgebra k) (⟨baseAlgebra k⟩ : BimoduleAlgebra k)
    (A := ⟨A⟩) (B := ⟨A⟩) M N e f

def derivedModuleTensorEquivalence (A : DGAlgebra.Algebra k) (M N : ModelEnd A)
    (e : ((explicitCurriedTensor A A A).obj M).obj N ≅ (toFlatDerived (A,A)).obj (flatUnit A))
    (f : ((explicitCurriedTensor A A A).obj N).obj M ≅ (toFlatDerived (A,A)).obj (flatUnit A)) :
    Derived A ≌ Derived A :=
  (flatModelModuleEquivalence A).symm.trans
    ((flatModuleTensorEquivalence A M N e f).trans (flatModelModuleEquivalence A))

def derivedModuleTensorFactors (A : DGAlgebra.Algebra k) (M N : ModelEnd A)
    (e : ((explicitCurriedTensor A A A).obj M).obj N ≅ (toFlatDerived (A,A)).obj (flatUnit A))
    (f : ((explicitCurriedTensor A A A).obj N).obj M ≅ (toFlatDerived (A,A)).obj (flatUnit A)) :
    (flatModelModuleEquivalence A).functor ⋙ (derivedModuleTensorEquivalence A M N e f).functor ≅
      (flatModuleTensorEquivalence A M N e f).functor ⋙ (flatModelModuleEquivalence A).functor :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (flatModelModuleEquivalence A).unitIso.symm _ ≪≫
      Functor.leftUnitor _

end
end MaoLuTiltingAction
