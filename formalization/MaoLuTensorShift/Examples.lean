import MaoLuTensorShift.NormalFormShift

namespace MaoLuTensorShift.Examples
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module DGAlgebra
open MaoLuKoszulDual MaoLuExt MaoLuBimod MaoLuTiltingAction MaoLuExactModels MaoLuConstantModules
noncomputable section
local instance tensorShiftExamplesDerivedCategory (S : Type) [CommRing S] : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

def rational_strict_shift1 (P : Bimod (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (n : ℤ) := tensorCentralShiftModuleIso P n

def rational_regular_image1 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (n : ℤ) := dpicModuleRegularShiftIso x n

theorem rational_unit_negative1 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := ℚ) (Truncated ℚ 3))) : NoNegativeSelfHom (modelObjectUnderlying (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (dpicModelObject (constantAlgebra (R := ℚ) (Truncated ℚ 3)) x)) := dpicUnderlying_noNegative x

theorem rational_tilting_negative1 (P : DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 3)) P) : NoNegativeSelfHom ((derivedForgetRightAction (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))).obj P) := twoSidedTilting_noNegative P hP

theorem rational_ordinary_negative1 (P : DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 3)) P) : NoNegativeSelfHom (ordinaryUnderlying P) := twoSidedTilting_ordinary_noNegative P hP

theorem rational_strict_ordinary_negative1 (M : Bimod (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (hM : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 3)) ((toDerivedBimodule _ _).obj M)) : MaoLuMinimalization.HasNoNegativeDerivedSelfHom (ordinaryComplex ((forgetRightAction _ _).obj M)) := strictTwoSidedTilting_ordinary_noNegative M hM

theorem rational_finite_model_form1 (P : DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 3)) P)
    (X : CochainComplex (ModuleCat (Truncated ℚ 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated ℚ 3) (X.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (Truncated ℚ 3))).obj X≅ordinaryUnderlying P) :
    ∃ p : ℤ, Nonempty (ordinaryUnderlying P≅(DerivedCategory.Q (C := ModuleCat (Truncated ℚ 3))).obj
      ((single (ModuleCat (Truncated ℚ 3)) (ComplexShape.up ℤ) p).obj (ModuleCat.of (Truncated ℚ 3) (Truncated ℚ 3)))) :=
  truncated3_finite_free_tilting_normal_form P hP X rank b hfinite e

def rational_strict_shift2 (P : Bimod (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (n : ℤ) := tensorCentralShiftModuleIso P n

def rational_regular_image2 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (n : ℤ) := dpicModuleRegularShiftIso x n

theorem rational_unit_negative2 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := ℚ) (Truncated ℚ 4))) : NoNegativeSelfHom (modelObjectUnderlying (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (dpicModelObject (constantAlgebra (R := ℚ) (Truncated ℚ 4)) x)) := dpicUnderlying_noNegative x

theorem rational_tilting_negative2 (P : DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 4)) P) : NoNegativeSelfHom ((derivedForgetRightAction (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))).obj P) := twoSidedTilting_noNegative P hP

theorem rational_ordinary_negative2 (P : DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 4)) P) : NoNegativeSelfHom (ordinaryUnderlying P) := twoSidedTilting_ordinary_noNegative P hP

theorem rational_strict_ordinary_negative2 (M : Bimod (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (hM : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 4)) ((toDerivedBimodule _ _).obj M)) : MaoLuMinimalization.HasNoNegativeDerivedSelfHom (ordinaryComplex ((forgetRightAction _ _).obj M)) := strictTwoSidedTilting_ordinary_noNegative M hM

theorem rational_finite_model_form2 (P : DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 4)) P)
    (X : CochainComplex (ModuleCat (Truncated ℚ 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated ℚ 4) (X.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (Truncated ℚ 4))).obj X≅ordinaryUnderlying P) :
    ∃ p : ℤ, Nonempty (ordinaryUnderlying P≅(DerivedCategory.Q (C := ModuleCat (Truncated ℚ 4))).obj
      ((single (ModuleCat (Truncated ℚ 4)) (ComplexShape.up ℤ) p).obj (ModuleCat.of (Truncated ℚ 4) (Truncated ℚ 4)))) :=
  truncated4_finite_free_tilting_normal_form P hP X rank b hfinite e

def paper_strict_shift1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : Bimod (constantAlgebra (R := K) (Truncated K 3)) (constantAlgebra (R := K) (Truncated K 3))) (n : ℤ) := tensorCentralShiftModuleIso P n

def paper_regular_image1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := K) (Truncated K 3))) (n : ℤ) := dpicModuleRegularShiftIso x n

theorem paper_unit_negative1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := K) (Truncated K 3))) : NoNegativeSelfHom (modelObjectUnderlying (constantAlgebra (R := K) (Truncated K 3)) (dpicModelObject (constantAlgebra (R := K) (Truncated K 3)) x)) := dpicUnderlying_noNegative x

theorem paper_tilting_negative1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (Truncated K 3)) (constantAlgebra (R := K) (Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 3)) P) : NoNegativeSelfHom ((derivedForgetRightAction (constantAlgebra (R := K) (Truncated K 3)) (constantAlgebra (R := K) (Truncated K 3))).obj P) := twoSidedTilting_noNegative P hP

theorem paper_ordinary_negative1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (Truncated K 3)) (constantAlgebra (R := K) (Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 3)) P) : NoNegativeSelfHom (ordinaryUnderlying P) := twoSidedTilting_ordinary_noNegative P hP

theorem paper_strict_ordinary_negative1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (M : Bimod (constantAlgebra (R := K) (Truncated K 3)) (constantAlgebra (R := K) (Truncated K 3))) (hM : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 3)) ((toDerivedBimodule _ _).obj M)) : MaoLuMinimalization.HasNoNegativeDerivedSelfHom (ordinaryComplex ((forgetRightAction _ _).obj M)) := strictTwoSidedTilting_ordinary_noNegative M hM

theorem paper_finite_model_form1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (Truncated K 3)) (constantAlgebra (R := K) (Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 3)) P)
    (X : CochainComplex (ModuleCat (Truncated K 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated K 3) (X.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (Truncated K 3))).obj X≅ordinaryUnderlying P) :
    ∃ p : ℤ, Nonempty (ordinaryUnderlying P≅(DerivedCategory.Q (C := ModuleCat (Truncated K 3))).obj
      ((single (ModuleCat (Truncated K 3)) (ComplexShape.up ℤ) p).obj (ModuleCat.of (Truncated K 3) (Truncated K 3)))) :=
  truncated3_finite_free_tilting_normal_form P hP X rank b hfinite e

def paper_strict_shift2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : Bimod (constantAlgebra (R := K) (Truncated K 4)) (constantAlgebra (R := K) (Truncated K 4))) (n : ℤ) := tensorCentralShiftModuleIso P n

def paper_regular_image2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := K) (Truncated K 4))) (n : ℤ) := dpicModuleRegularShiftIso x n

theorem paper_unit_negative2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := K) (Truncated K 4))) : NoNegativeSelfHom (modelObjectUnderlying (constantAlgebra (R := K) (Truncated K 4)) (dpicModelObject (constantAlgebra (R := K) (Truncated K 4)) x)) := dpicUnderlying_noNegative x

theorem paper_tilting_negative2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (Truncated K 4)) (constantAlgebra (R := K) (Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 4)) P) : NoNegativeSelfHom ((derivedForgetRightAction (constantAlgebra (R := K) (Truncated K 4)) (constantAlgebra (R := K) (Truncated K 4))).obj P) := twoSidedTilting_noNegative P hP

theorem paper_ordinary_negative2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (Truncated K 4)) (constantAlgebra (R := K) (Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 4)) P) : NoNegativeSelfHom (ordinaryUnderlying P) := twoSidedTilting_ordinary_noNegative P hP

theorem paper_strict_ordinary_negative2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (M : Bimod (constantAlgebra (R := K) (Truncated K 4)) (constantAlgebra (R := K) (Truncated K 4))) (hM : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 4)) ((toDerivedBimodule _ _).obj M)) : MaoLuMinimalization.HasNoNegativeDerivedSelfHom (ordinaryComplex ((forgetRightAction _ _).obj M)) := strictTwoSidedTilting_ordinary_noNegative M hM

theorem paper_finite_model_form2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (Truncated K 4)) (constantAlgebra (R := K) (Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 4)) P)
    (X : CochainComplex (ModuleCat (Truncated K 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated K 4) (X.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (Truncated K 4))).obj X≅ordinaryUnderlying P) :
    ∃ p : ℤ, Nonempty (ordinaryUnderlying P≅(DerivedCategory.Q (C := ModuleCat (Truncated K 4))).obj
      ((single (ModuleCat (Truncated K 4)) (ComplexShape.up ℤ) p).obj (ModuleCat.of (Truncated K 4) (Truncated K 4)))) :=
  truncated4_finite_free_tilting_normal_form P hP X rank b hfinite e

def characteristic2_strict_shift1 (P : Bimod (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (n : ℤ) := tensorCentralShiftModuleIso P n

def characteristic2_regular_image1 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (n : ℤ) := dpicModuleRegularShiftIso x n

theorem characteristic2_unit_negative1 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) : NoNegativeSelfHom (modelObjectUnderlying (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (dpicModelObject (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) x)) := dpicUnderlying_noNegative x

theorem characteristic2_tilting_negative1 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) P) : NoNegativeSelfHom ((derivedForgetRightAction (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))).obj P) := twoSidedTilting_noNegative P hP

theorem characteristic2_ordinary_negative1 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) P) : NoNegativeSelfHom (ordinaryUnderlying P) := twoSidedTilting_ordinary_noNegative P hP

theorem characteristic2_strict_ordinary_negative1 (M : Bimod (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (hM : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) ((toDerivedBimodule _ _).obj M)) : MaoLuMinimalization.HasNoNegativeDerivedSelfHom (ordinaryComplex ((forgetRightAction _ _).obj M)) := strictTwoSidedTilting_ordinary_noNegative M hM

theorem characteristic2_finite_model_form1 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) P)
    (X : CochainComplex (ModuleCat (Truncated (ZMod 2) 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated (ZMod 2) 3) (X.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 3))).obj X≅ordinaryUnderlying P) :
    ∃ p : ℤ, Nonempty (ordinaryUnderlying P≅(DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 3))).obj
      ((single (ModuleCat (Truncated (ZMod 2) 3)) (ComplexShape.up ℤ) p).obj (ModuleCat.of (Truncated (ZMod 2) 3) (Truncated (ZMod 2) 3)))) :=
  truncated3_finite_free_tilting_normal_form P hP X rank b hfinite e

def characteristic2_strict_shift2 (P : Bimod (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (n : ℤ) := tensorCentralShiftModuleIso P n

def characteristic2_regular_image2 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (n : ℤ) := dpicModuleRegularShiftIso x n

theorem characteristic2_unit_negative2 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) : NoNegativeSelfHom (modelObjectUnderlying (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (dpicModelObject (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) x)) := dpicUnderlying_noNegative x

theorem characteristic2_tilting_negative2 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) P) : NoNegativeSelfHom ((derivedForgetRightAction (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))).obj P) := twoSidedTilting_noNegative P hP

theorem characteristic2_ordinary_negative2 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) P) : NoNegativeSelfHom (ordinaryUnderlying P) := twoSidedTilting_ordinary_noNegative P hP

theorem characteristic2_strict_ordinary_negative2 (M : Bimod (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (hM : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) ((toDerivedBimodule _ _).obj M)) : MaoLuMinimalization.HasNoNegativeDerivedSelfHom (ordinaryComplex ((forgetRightAction _ _).obj M)) := strictTwoSidedTilting_ordinary_noNegative M hM

theorem characteristic2_finite_model_form2 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) P)
    (X : CochainComplex (ModuleCat (Truncated (ZMod 2) 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated (ZMod 2) 4) (X.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 4))).obj X≅ordinaryUnderlying P) :
    ∃ p : ℤ, Nonempty (ordinaryUnderlying P≅(DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 4))).obj
      ((single (ModuleCat (Truncated (ZMod 2) 4)) (ComplexShape.up ℤ) p).obj (ModuleCat.of (Truncated (ZMod 2) 4) (Truncated (ZMod 2) 4)))) :=
  truncated4_finite_free_tilting_normal_form P hP X rank b hfinite e

def integer_strict_shift1 (P : Bimod (constantAlgebra (R := ℤ) (Truncated ℤ 3)) (constantAlgebra (R := ℤ) (Truncated ℤ 3))) (n : ℤ) := tensorCentralShiftModuleIso P n

def integer_scalar_end1 (P : Bimod (constantAlgebra (R := ℤ) (Truncated ℤ 3)) (constantAlgebra (R := ℤ) (Truncated ℤ 3))) (s : (Truncated ℤ 3)) := leftScalarEnd P s

def integer_strict_shift2 (P : Bimod (constantAlgebra (R := ℤ) (Truncated ℤ 4)) (constantAlgebra (R := ℤ) (Truncated ℤ 4))) (n : ℤ) := tensorCentralShiftModuleIso P n

def integer_scalar_end2 (P : Bimod (constantAlgebra (R := ℤ) (Truncated ℤ 4)) (constantAlgebra (R := ℤ) (Truncated ℤ 4))) (s : (Truncated ℤ 4)) := leftScalarEnd P s

def rational_DG_model_form1 (P : DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 3)) P)
    (X : CochainComplex (ModuleCat (Truncated ℚ 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated ℚ 3) (X.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (Truncated ℚ 3))).obj X≅ordinaryUnderlying P) :=
  truncated3_finite_free_tilting_DG_normal_form P hP X rank b hfinite e

def rational_DG_model_form2 (P : DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 4)) P)
    (X : CochainComplex (ModuleCat (Truncated ℚ 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated ℚ 4) (X.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (Truncated ℚ 4))).obj X≅ordinaryUnderlying P) :=
  truncated4_finite_free_tilting_DG_normal_form P hP X rank b hfinite e

def paper_DG_model_form1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (Truncated K 3)) (constantAlgebra (R := K) (Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 3)) P)
    (X : CochainComplex (ModuleCat (Truncated K 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated K 3) (X.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (Truncated K 3))).obj X≅ordinaryUnderlying P) :=
  truncated3_finite_free_tilting_DG_normal_form P hP X rank b hfinite e

def paper_DG_model_form2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (Truncated K 4)) (constantAlgebra (R := K) (Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 4)) P)
    (X : CochainComplex (ModuleCat (Truncated K 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated K 4) (X.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (Truncated K 4))).obj X≅ordinaryUnderlying P) :=
  truncated4_finite_free_tilting_DG_normal_form P hP X rank b hfinite e

def characteristic2_DG_model_form1 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) P)
    (X : CochainComplex (ModuleCat (Truncated (ZMod 2) 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated (ZMod 2) 3) (X.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 3))).obj X≅ordinaryUnderlying P) :=
  truncated3_finite_free_tilting_DG_normal_form P hP X rank b hfinite e

def characteristic2_DG_model_form2 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) P)
    (X : CochainComplex (ModuleCat (Truncated (ZMod 2) 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated (ZMod 2) 4) (X.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 4))).obj X≅ordinaryUnderlying P) :=
  truncated4_finite_free_tilting_DG_normal_form P hP X rank b hfinite e

end
end MaoLuTensorShift.Examples
