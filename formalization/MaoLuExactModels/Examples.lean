import MaoLuExactModels.TiltingStage
import MaoLuExactModels.DPicOrdinary

namespace MaoLuExactModels.Examples
open CategoryTheory CategoryTheory.Limits DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuConstantModules MaoLuTiltingAction
noncomputable section
local instance examplesDerivedCategory (S : Type) [CommRing S] : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

def rational_shift1 := ordinaryShiftIso (regularModule (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (-2)

def rational_derived_shift1 := (ordinaryDerivedEquivalence (R := ℚ) (S := (Truncated ℚ 3))).functor.commShiftIso (-2)

theorem rational_regular_negative1 : NoNegativeSelfHom ((toDerived (constantAlgebra (R := ℚ) (Truncated ℚ 3))).obj (regularModule (constantAlgebra (R := ℚ) (Truncated ℚ 3)))) := regularDerived_noNegative

theorem rational_regular_comm1 : CommutativeEnd ((toDerived (constantAlgebra (R := ℚ) (Truncated ℚ 3))).obj (regularModule (constantAlgebra (R := ℚ) (Truncated ℚ 3)))) := regularDerived_commutativeEnd

theorem rational_tilting_end1 (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 3)) P) : CommutativeEnd (ordinaryUnderlying P) := twoSidedTilting_ordinary_commutativeEnd P hP

theorem rational_tilting_compact1 (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 3)) P) : MaoLuCompact.IsCompact.{1,1,0} (ordinaryUnderlying P) := twoSidedTilting_ordinary_compact P hP

theorem rational_stage1 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := ℚ) (Truncated ℚ 3))) :
    ∃ N : LeftModule (constantAlgebra (R := ℚ) (Truncated ℚ 3)), ∃ n,
      ∃ j : modelObjectUnderlying (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (dpicModelObject (constantAlgebra (R := ℚ) (Truncated ℚ 3)) x)⟶(toDerived (constantAlgebra (R := ℚ) (Truncated ℚ 3))).obj (moduleResolutionStage N n).source,
      ∃ z : (toDerived (constantAlgebra (R := ℚ) (Truncated ℚ 3))).obj (moduleResolutionStage N n).source⟶modelObjectUnderlying (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (dpicModelObject (constantAlgebra (R := ℚ) (Truncated ℚ 3)) x),
        j≫z=𝟙 (modelObjectUnderlying (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (dpicModelObject (constantAlgebra (R := ℚ) (Truncated ℚ 3)) x)) :=
  dpicUnderlying_resolution_stage_retract (constantAlgebra (R := ℚ) (Truncated ℚ 3)) x

def rational_shift2 := ordinaryShiftIso (regularModule (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (-2)

def rational_derived_shift2 := (ordinaryDerivedEquivalence (R := ℚ) (S := (Truncated ℚ 4))).functor.commShiftIso (-2)

theorem rational_regular_negative2 : NoNegativeSelfHom ((toDerived (constantAlgebra (R := ℚ) (Truncated ℚ 4))).obj (regularModule (constantAlgebra (R := ℚ) (Truncated ℚ 4)))) := regularDerived_noNegative

theorem rational_regular_comm2 : CommutativeEnd ((toDerived (constantAlgebra (R := ℚ) (Truncated ℚ 4))).obj (regularModule (constantAlgebra (R := ℚ) (Truncated ℚ 4)))) := regularDerived_commutativeEnd

theorem rational_tilting_end2 (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 4)) P) : CommutativeEnd (ordinaryUnderlying P) := twoSidedTilting_ordinary_commutativeEnd P hP

theorem rational_tilting_compact2 (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (Truncated ℚ 4)) P) : MaoLuCompact.IsCompact.{1,1,0} (ordinaryUnderlying P) := twoSidedTilting_ordinary_compact P hP

theorem rational_stage2 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := ℚ) (Truncated ℚ 4))) :
    ∃ N : LeftModule (constantAlgebra (R := ℚ) (Truncated ℚ 4)), ∃ n,
      ∃ j : modelObjectUnderlying (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (dpicModelObject (constantAlgebra (R := ℚ) (Truncated ℚ 4)) x)⟶(toDerived (constantAlgebra (R := ℚ) (Truncated ℚ 4))).obj (moduleResolutionStage N n).source,
      ∃ z : (toDerived (constantAlgebra (R := ℚ) (Truncated ℚ 4))).obj (moduleResolutionStage N n).source⟶modelObjectUnderlying (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (dpicModelObject (constantAlgebra (R := ℚ) (Truncated ℚ 4)) x),
        j≫z=𝟙 (modelObjectUnderlying (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (dpicModelObject (constantAlgebra (R := ℚ) (Truncated ℚ 4)) x)) :=
  dpicUnderlying_resolution_stage_retract (constantAlgebra (R := ℚ) (Truncated ℚ 4)) x

def paper_shift1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := ordinaryShiftIso (regularModule (constantAlgebra (R := K) (Truncated K 3))) (-2)

def paper_derived_shift1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := (ordinaryDerivedEquivalence (R := K) (S := (Truncated K 3))).functor.commShiftIso (-2)

theorem paper_regular_negative1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : NoNegativeSelfHom ((toDerived (constantAlgebra (R := K) (Truncated K 3))).obj (regularModule (constantAlgebra (R := K) (Truncated K 3)))) := regularDerived_noNegative

theorem paper_regular_comm1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : CommutativeEnd ((toDerived (constantAlgebra (R := K) (Truncated K 3))).obj (regularModule (constantAlgebra (R := K) (Truncated K 3)))) := regularDerived_commutativeEnd

theorem paper_tilting_end1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := K) (Truncated K 3)) (constantAlgebra (R := K) (Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 3)) P) : CommutativeEnd (ordinaryUnderlying P) := twoSidedTilting_ordinary_commutativeEnd P hP

theorem paper_tilting_compact1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := K) (Truncated K 3)) (constantAlgebra (R := K) (Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 3)) P) : MaoLuCompact.IsCompact.{1,1,0} (ordinaryUnderlying P) := twoSidedTilting_ordinary_compact P hP

theorem paper_stage1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := K) (Truncated K 3))) :
    ∃ N : LeftModule (constantAlgebra (R := K) (Truncated K 3)), ∃ n,
      ∃ j : modelObjectUnderlying (constantAlgebra (R := K) (Truncated K 3)) (dpicModelObject (constantAlgebra (R := K) (Truncated K 3)) x)⟶(toDerived (constantAlgebra (R := K) (Truncated K 3))).obj (moduleResolutionStage N n).source,
      ∃ z : (toDerived (constantAlgebra (R := K) (Truncated K 3))).obj (moduleResolutionStage N n).source⟶modelObjectUnderlying (constantAlgebra (R := K) (Truncated K 3)) (dpicModelObject (constantAlgebra (R := K) (Truncated K 3)) x),
        j≫z=𝟙 (modelObjectUnderlying (constantAlgebra (R := K) (Truncated K 3)) (dpicModelObject (constantAlgebra (R := K) (Truncated K 3)) x)) :=
  dpicUnderlying_resolution_stage_retract (constantAlgebra (R := K) (Truncated K 3)) x

def paper_shift2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := ordinaryShiftIso (regularModule (constantAlgebra (R := K) (Truncated K 4))) (-2)

def paper_derived_shift2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := (ordinaryDerivedEquivalence (R := K) (S := (Truncated K 4))).functor.commShiftIso (-2)

theorem paper_regular_negative2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : NoNegativeSelfHom ((toDerived (constantAlgebra (R := K) (Truncated K 4))).obj (regularModule (constantAlgebra (R := K) (Truncated K 4)))) := regularDerived_noNegative

theorem paper_regular_comm2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : CommutativeEnd ((toDerived (constantAlgebra (R := K) (Truncated K 4))).obj (regularModule (constantAlgebra (R := K) (Truncated K 4)))) := regularDerived_commutativeEnd

theorem paper_tilting_end2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := K) (Truncated K 4)) (constantAlgebra (R := K) (Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 4)) P) : CommutativeEnd (ordinaryUnderlying P) := twoSidedTilting_ordinary_commutativeEnd P hP

theorem paper_tilting_compact2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := K) (Truncated K 4)) (constantAlgebra (R := K) (Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (Truncated K 4)) P) : MaoLuCompact.IsCompact.{1,1,0} (ordinaryUnderlying P) := twoSidedTilting_ordinary_compact P hP

theorem paper_stage2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := K) (Truncated K 4))) :
    ∃ N : LeftModule (constantAlgebra (R := K) (Truncated K 4)), ∃ n,
      ∃ j : modelObjectUnderlying (constantAlgebra (R := K) (Truncated K 4)) (dpicModelObject (constantAlgebra (R := K) (Truncated K 4)) x)⟶(toDerived (constantAlgebra (R := K) (Truncated K 4))).obj (moduleResolutionStage N n).source,
      ∃ z : (toDerived (constantAlgebra (R := K) (Truncated K 4))).obj (moduleResolutionStage N n).source⟶modelObjectUnderlying (constantAlgebra (R := K) (Truncated K 4)) (dpicModelObject (constantAlgebra (R := K) (Truncated K 4)) x),
        j≫z=𝟙 (modelObjectUnderlying (constantAlgebra (R := K) (Truncated K 4)) (dpicModelObject (constantAlgebra (R := K) (Truncated K 4)) x)) :=
  dpicUnderlying_resolution_stage_retract (constantAlgebra (R := K) (Truncated K 4)) x

def characteristic2_shift1 := ordinaryShiftIso (regularModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (-2)

def characteristic2_derived_shift1 := (ordinaryDerivedEquivalence (R := (ZMod 2)) (S := (Truncated (ZMod 2) 3))).functor.commShiftIso (-2)

theorem characteristic2_regular_negative1 : NoNegativeSelfHom ((toDerived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))).obj (regularModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)))) := regularDerived_noNegative

theorem characteristic2_regular_comm1 : CommutativeEnd ((toDerived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))).obj (regularModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)))) := regularDerived_commutativeEnd

theorem characteristic2_tilting_end1 (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) P) : CommutativeEnd (ordinaryUnderlying P) := twoSidedTilting_ordinary_commutativeEnd P hP

theorem characteristic2_tilting_compact1 (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) P) : MaoLuCompact.IsCompact.{1,1,0} (ordinaryUnderlying P) := twoSidedTilting_ordinary_compact P hP

theorem characteristic2_stage1 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) :
    ∃ N : LeftModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)), ∃ n,
      ∃ j : modelObjectUnderlying (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (dpicModelObject (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) x)⟶(toDerived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))).obj (moduleResolutionStage N n).source,
      ∃ z : (toDerived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))).obj (moduleResolutionStage N n).source⟶modelObjectUnderlying (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (dpicModelObject (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) x),
        j≫z=𝟙 (modelObjectUnderlying (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (dpicModelObject (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) x)) :=
  dpicUnderlying_resolution_stage_retract (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) x

def characteristic2_shift2 := ordinaryShiftIso (regularModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (-2)

def characteristic2_derived_shift2 := (ordinaryDerivedEquivalence (R := (ZMod 2)) (S := (Truncated (ZMod 2) 4))).functor.commShiftIso (-2)

theorem characteristic2_regular_negative2 : NoNegativeSelfHom ((toDerived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))).obj (regularModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)))) := regularDerived_noNegative

theorem characteristic2_regular_comm2 : CommutativeEnd ((toDerived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))).obj (regularModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)))) := regularDerived_commutativeEnd

theorem characteristic2_tilting_end2 (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) P) : CommutativeEnd (ordinaryUnderlying P) := twoSidedTilting_ordinary_commutativeEnd P hP

theorem characteristic2_tilting_compact2 (P : MaoLuBimod.DerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) P) : MaoLuCompact.IsCompact.{1,1,0} (ordinaryUnderlying P) := twoSidedTilting_ordinary_compact P hP

theorem characteristic2_stage2 (x : MaoLuDerivedTensor.DPic (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) :
    ∃ N : LeftModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)), ∃ n,
      ∃ j : modelObjectUnderlying (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (dpicModelObject (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) x)⟶(toDerived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))).obj (moduleResolutionStage N n).source,
      ∃ z : (toDerived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))).obj (moduleResolutionStage N n).source⟶modelObjectUnderlying (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (dpicModelObject (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) x),
        j≫z=𝟙 (modelObjectUnderlying (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (dpicModelObject (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) x)) :=
  dpicUnderlying_resolution_stage_retract (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) x

theorem integer_regular_negative1 : NoNegativeSelfHom ((toDerived (constantAlgebra (R := ℤ) (Truncated ℤ 3))).obj (regularModule (constantAlgebra (R := ℤ) (Truncated ℤ 3)))) := regularDerived_noNegative

theorem integer_stage1 : ∃ n,
    ∃ j : (toDerived (constantAlgebra (R := ℤ) (Truncated ℤ 3))).obj (regularModule (constantAlgebra (R := ℤ) (Truncated ℤ 3)))⟶(toDerived (constantAlgebra (R := ℤ) (Truncated ℤ 3))).obj (moduleResolutionStage (regularModule (constantAlgebra (R := ℤ) (Truncated ℤ 3))) n).source,
      j≫(toDerived (constantAlgebra (R := ℤ) (Truncated ℤ 3))).map (moduleResolutionStage (regularModule (constantAlgebra (R := ℤ) (Truncated ℤ 3))) n).augmentation=
        𝟙 ((toDerived (constantAlgebra (R := ℤ) (Truncated ℤ 3))).obj (regularModule (constantAlgebra (R := ℤ) (Truncated ℤ 3)))) :=
  compact_derived_resolution_stage_retract (constantAlgebra (R := ℤ) (Truncated ℤ 3)) _ (regularDerived_compact (constantAlgebra (R := ℤ) (Truncated ℤ 3)))

theorem integer_regular_negative2 : NoNegativeSelfHom ((toDerived (constantAlgebra (R := ℤ) (Truncated ℤ 4))).obj (regularModule (constantAlgebra (R := ℤ) (Truncated ℤ 4)))) := regularDerived_noNegative

theorem integer_stage2 : ∃ n,
    ∃ j : (toDerived (constantAlgebra (R := ℤ) (Truncated ℤ 4))).obj (regularModule (constantAlgebra (R := ℤ) (Truncated ℤ 4)))⟶(toDerived (constantAlgebra (R := ℤ) (Truncated ℤ 4))).obj (moduleResolutionStage (regularModule (constantAlgebra (R := ℤ) (Truncated ℤ 4))) n).source,
      j≫(toDerived (constantAlgebra (R := ℤ) (Truncated ℤ 4))).map (moduleResolutionStage (regularModule (constantAlgebra (R := ℤ) (Truncated ℤ 4))) n).augmentation=
        𝟙 ((toDerived (constantAlgebra (R := ℤ) (Truncated ℤ 4))).obj (regularModule (constantAlgebra (R := ℤ) (Truncated ℤ 4)))) :=
  compact_derived_resolution_stage_retract (constantAlgebra (R := ℤ) (Truncated ℤ 4)) _ (regularDerived_compact (constantAlgebra (R := ℤ) (Truncated ℤ 4)))

end
end MaoLuExactModels.Examples
