import MaoLuExactModels.RegularSelfHom
import MaoLuExactModels.ZeroTransport

namespace MaoLuExactModels
open CategoryTheory CategoryTheory.Limits DGAlgebra MaoLuKoszulDual MaoLuTiltingAction MaoLuBimod
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

theorem dpicUnderlying_commutativeEnd (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := k) S)) :
    CommutativeEnd (modelObjectUnderlying _ (dpicModelObject _ x)) :=
  commutativeEnd_of_iso (dpicModuleRegularIso _ x)
    (commutativeEnd_map_equivalence (dpicModuleEquivalence _ x) _ regularDerived_commutativeEnd)

theorem dpicUnderlying_not_isZero [Nontrivial S] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := k) S)) :
    ¬IsZero (modelObjectUnderlying _ (dpicModelObject _ x)) := by
  intro hz
  exact nonzero_map_equivalence (dpicModuleEquivalence _ x) _ regularDerived_not_isZero
    ((dpicModuleRegularIso _ x).isZero_iff.mpr hz)

def dpicRepresentativeUnderlyingIso (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := k) S))
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S)) (hP : toSkeleton P=x.val) :
    modelObjectUnderlying _ (dpicModelObject _ x) ≅
      (derivedForgetRightAction (constantAlgebra S) (constantAlgebra S)).obj P :=
  (derivedForgetRightAction (constantAlgebra S) (constantAlgebra S)).mapIso
    (toSkeleton_eq_toSkeleton_iff.mp ((dpicModelObject_class _ x).trans hP.symm)).some

theorem dpicRepresentative_commutativeEnd (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := k) S))
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S)) (hP : toSkeleton P=x.val) :
    CommutativeEnd ((derivedForgetRightAction (constantAlgebra S) (constantAlgebra S)).obj P) :=
  commutativeEnd_of_iso (dpicRepresentativeUnderlyingIso x P hP) (dpicUnderlying_commutativeEnd x)

theorem dpicRepresentative_not_isZero [Nontrivial S] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := k) S))
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S)) (hP : toSkeleton P=x.val) :
    ¬IsZero ((derivedForgetRightAction (constantAlgebra S) (constantAlgebra S)).obj P) :=
  fun hz => dpicUnderlying_not_isZero x ((dpicRepresentativeUnderlyingIso x P hP).isZero_iff.mpr hz)

theorem twoSidedTilting_commutativeEnd
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) P) :
    CommutativeEnd ((derivedForgetRightAction (constantAlgebra S) (constantAlgebra S)).obj P) :=
  dpicRepresentative_commutativeEnd (MaoLuDerivedTensor.tiltingClass _ P hP) P
    (MaoLuDerivedTensor.tiltingClass_val _ P hP).symm

theorem twoSidedTilting_not_isZero [Nontrivial S]
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) P) :
    ¬IsZero ((derivedForgetRightAction (constantAlgebra S) (constantAlgebra S)).obj P) :=
  dpicRepresentative_not_isZero (MaoLuDerivedTensor.tiltingClass _ P hP) P
    (MaoLuDerivedTensor.tiltingClass_val _ P hP).symm

end
end MaoLuExactModels
