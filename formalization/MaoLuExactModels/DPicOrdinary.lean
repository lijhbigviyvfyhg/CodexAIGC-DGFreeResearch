import MaoLuExactModels.DPicEnd

namespace MaoLuExactModels
open CategoryTheory CategoryTheory.Limits DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuBimod
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]
local instance dpicOrdinaryDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

def ordinaryUnderlying
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S)) : DerivedCategory (ModuleCat S) :=
  ordinaryDerivedEquivalence.functor.obj ((derivedForgetRightAction _ _).obj P)

theorem twoSidedTilting_ordinary_compact
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) P) :
    MaoLuCompact.IsCompact.{1,1,0} (ordinaryUnderlying P) :=
  ordinaryDerived_preserves_compact _ (MaoLuTiltingAction.twoSidedTilting_left_compact _ P hP)

theorem twoSidedTilting_ordinary_commutativeEnd
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) P) :
    CommutativeEnd (ordinaryUnderlying P) :=
  (ordinaryDerived_commutativeEnd_iff _).mpr (twoSidedTilting_commutativeEnd P hP)

theorem twoSidedTilting_ordinary_not_isZero [Nontrivial S]
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) P) :
    ¬IsZero (ordinaryUnderlying P) :=
  nonzero_map_equivalence ordinaryDerivedEquivalence _ (twoSidedTilting_not_isZero P hP)

def strictOrdinaryUnderlyingIso (M : Bimod (constantAlgebra (R := k) S) (constantAlgebra S)) :
    ordinaryUnderlying ((toDerivedBimodule _ _).obj M) ≅
      (DerivedCategory.Q (C := ModuleCat S)).obj (ordinaryComplex ((forgetRightAction _ _).obj M)) :=
  ordinaryDerivedEquivalence.functor.mapIso ((derivedForgetRightActionFactors _ _).app M) ≪≫
    ordinaryDerivedEquivalenceFactors.app _

theorem strictTwoSidedTilting_ordinary_compact
    (M : Bimod (constantAlgebra (R := k) S) (constantAlgebra S))
    (hM : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) ((toDerivedBimodule _ _).obj M)) :
    MaoLuCompact.IsCompact.{1,1,0} ((DerivedCategory.Q (C := ModuleCat S)).obj
      (ordinaryComplex ((forgetRightAction _ _).obj M))) :=
  MaoLuCompact.isCompact_of_iso (strictOrdinaryUnderlyingIso M) (twoSidedTilting_ordinary_compact _ hM)

theorem strictTwoSidedTilting_ordinary_commutativeEnd
    (M : Bimod (constantAlgebra (R := k) S) (constantAlgebra S))
    (hM : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) ((toDerivedBimodule _ _).obj M)) :
    MaoLuMinimalization.HasCommutativeDerivedEnd (ordinaryComplex ((forgetRightAction _ _).obj M)) :=
  commutativeEnd_of_iso (strictOrdinaryUnderlyingIso M) (twoSidedTilting_ordinary_commutativeEnd _ hM)

theorem strictTwoSidedTilting_ordinary_not_isZero [Nontrivial S]
    (M : Bimod (constantAlgebra (R := k) S) (constantAlgebra S))
    (hM : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) ((toDerivedBimodule _ _).obj M)) :
    ¬IsZero ((DerivedCategory.Q (C := ModuleCat S)).obj (ordinaryComplex ((forgetRightAction _ _).obj M))) :=
  fun hz => twoSidedTilting_ordinary_not_isZero _ hM ((strictOrdinaryUnderlyingIso M).isZero_iff.mpr hz)

end
end MaoLuExactModels
