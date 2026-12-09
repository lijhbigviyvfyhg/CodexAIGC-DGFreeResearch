import MaoLuTiltingAction.TiltingCompact

namespace MaoLuTiltingAction.Examples
open CategoryTheory CategoryTheory.Limits DGAlgebra MaoLuKoszulDual MaoLuExt MaoLuDerivedPairs
noncomputable section

def rational_action1 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := ℚ) (Truncated ℚ 3))) := dpicModuleEquivalence (constantAlgebra (R := ℚ) (Truncated ℚ 3)) x

theorem rational_class1 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := ℚ) (Truncated ℚ 3))) : toSkeleton ((flatBimoduleDerivedEquivalence ((constantAlgebra (R := ℚ) (Truncated ℚ 3)),(constantAlgebra (R := ℚ) (Truncated ℚ 3)))).functor.obj (dpicModelObject (constantAlgebra (R := ℚ) (Truncated ℚ 3)) x))=x.val := dpicModelObject_class (constantAlgebra (R := ℚ) (Truncated ℚ 3)) x

def rational_image1 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := ℚ) (Truncated ℚ 3))) := dpicModuleRegularIso (constantAlgebra (R := ℚ) (Truncated ℚ 3)) x

theorem rational_compact1 (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 3)) P) : MaoLuCompact.IsCompact.{1,1,0} ((MaoLuBimod.derivedForgetRightAction (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))).obj P) := twoSidedTilting_left_compact (constantAlgebra (R := ℚ) (Truncated ℚ 3)) P hP

def rational_base1 := derivedBaseBimoduleEquivalence (constantAlgebra (R := ℚ) (Truncated ℚ 3))

theorem rational_regular_compact1 : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := ℚ) (Truncated ℚ 3))).obj (regularModule (constantAlgebra (R := ℚ) (Truncated ℚ 3)))) := regularDerived_compact (constantAlgebra (R := ℚ) (Truncated ℚ 3))

def rational_action2 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := ℚ) (Truncated ℚ 4))) := dpicModuleEquivalence (constantAlgebra (R := ℚ) (Truncated ℚ 4)) x

theorem rational_class2 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := ℚ) (Truncated ℚ 4))) : toSkeleton ((flatBimoduleDerivedEquivalence ((constantAlgebra (R := ℚ) (Truncated ℚ 4)),(constantAlgebra (R := ℚ) (Truncated ℚ 4)))).functor.obj (dpicModelObject (constantAlgebra (R := ℚ) (Truncated ℚ 4)) x))=x.val := dpicModelObject_class (constantAlgebra (R := ℚ) (Truncated ℚ 4)) x

def rational_image2 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := ℚ) (Truncated ℚ 4))) := dpicModuleRegularIso (constantAlgebra (R := ℚ) (Truncated ℚ 4)) x

theorem rational_compact2 (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 4)) P) : MaoLuCompact.IsCompact.{1,1,0} ((MaoLuBimod.derivedForgetRightAction (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))).obj P) := twoSidedTilting_left_compact (constantAlgebra (R := ℚ) (Truncated ℚ 4)) P hP

def rational_base2 := derivedBaseBimoduleEquivalence (constantAlgebra (R := ℚ) (Truncated ℚ 4))

theorem rational_regular_compact2 : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := ℚ) (Truncated ℚ 4))).obj (regularModule (constantAlgebra (R := ℚ) (Truncated ℚ 4)))) := regularDerived_compact (constantAlgebra (R := ℚ) (Truncated ℚ 4))

def paper_action1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := K) (Truncated K 3))) := dpicModuleEquivalence (constantAlgebra (R := K) (Truncated K 3)) x

theorem paper_class1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := K) (Truncated K 3))) : toSkeleton ((flatBimoduleDerivedEquivalence ((constantAlgebra (R := K) (Truncated K 3)),(constantAlgebra (R := K) (Truncated K 3)))).functor.obj (dpicModelObject (constantAlgebra (R := K) (Truncated K 3)) x))=x.val := dpicModelObject_class (constantAlgebra (R := K) (Truncated K 3)) x

def paper_image1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := K) (Truncated K 3))) := dpicModuleRegularIso (constantAlgebra (R := K) (Truncated K 3)) x

theorem paper_compact1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := K) (Truncated K 3)) (constantAlgebra (R := K) (Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 3)) P) : MaoLuCompact.IsCompact.{1,1,0} ((MaoLuBimod.derivedForgetRightAction (constantAlgebra (R := K) (Truncated K 3)) (constantAlgebra (R := K) (Truncated K 3))).obj P) := twoSidedTilting_left_compact (constantAlgebra (R := K) (Truncated K 3)) P hP

def paper_base1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := derivedBaseBimoduleEquivalence (constantAlgebra (R := K) (Truncated K 3))

theorem paper_regular_compact1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := K) (Truncated K 3))).obj (regularModule (constantAlgebra (R := K) (Truncated K 3)))) := regularDerived_compact (constantAlgebra (R := K) (Truncated K 3))

def paper_action2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := K) (Truncated K 4))) := dpicModuleEquivalence (constantAlgebra (R := K) (Truncated K 4)) x

theorem paper_class2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := K) (Truncated K 4))) : toSkeleton ((flatBimoduleDerivedEquivalence ((constantAlgebra (R := K) (Truncated K 4)),(constantAlgebra (R := K) (Truncated K 4)))).functor.obj (dpicModelObject (constantAlgebra (R := K) (Truncated K 4)) x))=x.val := dpicModelObject_class (constantAlgebra (R := K) (Truncated K 4)) x

def paper_image2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := K) (Truncated K 4))) := dpicModuleRegularIso (constantAlgebra (R := K) (Truncated K 4)) x

theorem paper_compact2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := K) (Truncated K 4)) (constantAlgebra (R := K) (Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 4)) P) : MaoLuCompact.IsCompact.{1,1,0} ((MaoLuBimod.derivedForgetRightAction (constantAlgebra (R := K) (Truncated K 4)) (constantAlgebra (R := K) (Truncated K 4))).obj P) := twoSidedTilting_left_compact (constantAlgebra (R := K) (Truncated K 4)) P hP

def paper_base2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := derivedBaseBimoduleEquivalence (constantAlgebra (R := K) (Truncated K 4))

theorem paper_regular_compact2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := K) (Truncated K 4))).obj (regularModule (constantAlgebra (R := K) (Truncated K 4)))) := regularDerived_compact (constantAlgebra (R := K) (Truncated K 4))

def characteristic2_action1 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) := dpicModuleEquivalence (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) x

theorem characteristic2_class1 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) : toSkeleton ((flatBimoduleDerivedEquivalence ((constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)),(constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)))).functor.obj (dpicModelObject (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) x))=x.val := dpicModelObject_class (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) x

def characteristic2_image1 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) := dpicModuleRegularIso (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) x

theorem characteristic2_compact1 (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) P) : MaoLuCompact.IsCompact.{1,1,0} ((MaoLuBimod.derivedForgetRightAction (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))).obj P) := twoSidedTilting_left_compact (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) P hP

def characteristic2_base1 := derivedBaseBimoduleEquivalence (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))

theorem characteristic2_regular_compact1 : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))).obj (regularModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)))) := regularDerived_compact (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))

def characteristic2_action2 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) := dpicModuleEquivalence (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) x

theorem characteristic2_class2 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) : toSkeleton ((flatBimoduleDerivedEquivalence ((constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)),(constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)))).functor.obj (dpicModelObject (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) x))=x.val := dpicModelObject_class (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) x

def characteristic2_image2 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) := dpicModuleRegularIso (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) x

theorem characteristic2_compact2 (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) P) : MaoLuCompact.IsCompact.{1,1,0} ((MaoLuBimod.derivedForgetRightAction (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))).obj P) := twoSidedTilting_left_compact (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) P hP

def characteristic2_base2 := derivedBaseBimoduleEquivalence (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))

theorem characteristic2_regular_compact2 : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))).obj (regularModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)))) := regularDerived_compact (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))

def integer_base1 := derivedBaseBimoduleEquivalence (constantAlgebra (R := ℤ) (Truncated ℤ 3))

theorem integer_regular_compact1 : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := ℤ) (Truncated ℤ 3))).obj (regularModule (constantAlgebra (R := ℤ) (Truncated ℤ 3)))) := regularDerived_compact (constantAlgebra (R := ℤ) (Truncated ℤ 3))

def integer_base2 := derivedBaseBimoduleEquivalence (constantAlgebra (R := ℤ) (Truncated ℤ 4))

theorem integer_regular_compact2 : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := ℤ) (Truncated ℤ 4))).obj (regularModule (constantAlgebra (R := ℤ) (Truncated ℤ 4)))) := regularDerived_compact (constantAlgebra (R := ℤ) (Truncated ℤ 4))


end
end MaoLuTiltingAction.Examples
