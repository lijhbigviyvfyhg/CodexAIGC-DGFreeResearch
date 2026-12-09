import MaoLuTensorShift.TiltingNegative

namespace MaoLuTensorShift
open CategoryTheory DGAlgebra MaoLuKoszulDual MaoLuBimod MaoLuExactModels MaoLuConstantModules
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]
local instance tiltingNegativeDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem twoSidedTilting_ordinary_noNegative
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) P) :
    NoNegativeSelfHom (ordinaryUnderlying P) :=
  (ordinaryDerived_noNegative_iff _).mpr (twoSidedTilting_noNegative P hP)

theorem strictTwoSidedTilting_ordinary_noNegative
    (M : Bimod (constantAlgebra (R := k) S) (constantAlgebra S))
    (hM : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) ((toDerivedBimodule _ _).obj M)) :
    MaoLuMinimalization.HasNoNegativeDerivedSelfHom (ordinaryComplex ((forgetRightAction _ _).obj M)) :=
  (cochain_noNegative_iff _).mp
    (noNegativeSelfHom_of_iso (strictOrdinaryUnderlyingIso M) (twoSidedTilting_ordinary_noNegative _ hM))

end
end MaoLuTensorShift
