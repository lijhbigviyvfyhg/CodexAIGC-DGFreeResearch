import MaoLuTensorShift.NegativeTransport
import MaoLuTensorShift.TensorRegularShift

namespace MaoLuTensorShift
open CategoryTheory DGAlgebra MaoLuKoszulDual MaoLuBimod MaoLuTiltingAction MaoLuExactModels
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

theorem dpicUnderlying_noNegative (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := k) S)) :
    NoNegativeSelfHom (modelObjectUnderlying (constantAlgebra S) (dpicModelObject (constantAlgebra S) x)) :=
  noNegativeSelfHom_of_equivalence_shifted_images (dpicModuleEquivalence (constantAlgebra S) x) _ _
    (dpicModuleRegularIso (constantAlgebra S) x) (dpicModuleRegularShiftIso x) regularDerived_noNegative

theorem dpicRepresentative_noNegative (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := k) S))
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S)) (hP : toSkeleton P=x.val) :
    NoNegativeSelfHom ((derivedForgetRightAction (constantAlgebra S) (constantAlgebra S)).obj P) :=
  noNegativeSelfHom_of_iso (dpicRepresentativeUnderlyingIso x P hP) (dpicUnderlying_noNegative x)

theorem twoSidedTilting_noNegative
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) P) :
    NoNegativeSelfHom ((derivedForgetRightAction (constantAlgebra S) (constantAlgebra S)).obj P) :=
  dpicRepresentative_noNegative (MaoLuDerivedTensor.tiltingClass _ P hP) P
    (MaoLuDerivedTensor.tiltingClass_val _ P hP).symm

theorem strictTwoSidedTilting_noNegative
    (M : Bimod (constantAlgebra (R := k) S) (constantAlgebra S))
    (hM : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) ((toDerivedBimodule _ _).obj M)) :
    NoNegativeSelfHom ((toDerived (constantAlgebra S)).obj ((forgetRightAction _ _).obj M)) :=
  noNegativeSelfHom_of_iso ((derivedForgetRightActionFactors _ _).app M) (twoSidedTilting_noNegative _ hM)

end
end MaoLuTensorShift
