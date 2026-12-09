import MaoLuTiltingAction.ZeroTwist
import MaoLuTiltingAction.RegularImage

namespace MaoLuTiltingAction
open CategoryTheory DGAlgebra MaoLuCompact
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem regularHomotopyDerived_compact (A : DGAlgebra.Algebra R) :
    MaoLuCompact.IsCompact.{u+1,u+1,u} ((strictToHomotopyDerived A).obj (regularModule A)) :=
  isCompact_of_iso ((strictToHomotopyDerived A).mapIso (regularCellSourceIso A))
    (finiteCell_derived_compact (regularCellData A))

theorem regularDerived_compact (A : DGAlgebra.Algebra R) :
    MaoLuCompact.IsCompact.{u+1,u+1,u} ((toDerived A).obj (regularModule A)) :=
  isCompact_of_iso ((derivedEquivalenceInverseFactors A).app (regularModule A))
    (compact_map_equivalence (derivedEquivalence A).symm (regularHomotopyDerived_compact A))

variable {k : Type} [Field k]

theorem dpicUnderlying_compact (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A) :
    MaoLuCompact.IsCompact.{1,1,0} (modelObjectUnderlying A (dpicModelObject A x)) :=
  isCompact_of_iso (dpicModuleRegularIso A x)
    (dpicModule_preserves_compact A x _ (regularDerived_compact A))

theorem dpicRepresentative_left_compact (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A)
    (P : MaoLuBimod.DerivedBimodule A A) (hP : toSkeleton P=x.val) :
    MaoLuCompact.IsCompact.{1,1,0} ((MaoLuBimod.derivedForgetRightAction A A).obj P) := by
  let e : (MaoLuDerivedPairs.flatBimoduleDerivedEquivalence (A,A)).functor.obj (dpicModelObject A x) ≅ P :=
    (toSkeleton_eq_toSkeleton_iff.mp ((dpicModelObject_class A x).trans hP.symm)).some
  exact isCompact_of_iso ((MaoLuBimod.derivedForgetRightAction A A).mapIso e) (dpicUnderlying_compact A x)

theorem strictDPicRepresentative_left_compact (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A)
    (M : Bimod A A) (hM : toSkeleton ((MaoLuBimod.toDerivedBimodule A A).obj M)=x.val) :
    MaoLuCompact.IsCompact.{1,1,0} ((toDerived A).obj ((MaoLuBimod.forgetRightAction A A).obj M)) :=
  isCompact_of_iso ((MaoLuBimod.derivedForgetRightActionFactors A A).app M)
    (dpicRepresentative_left_compact A x _ hM)

end
end MaoLuTiltingAction
