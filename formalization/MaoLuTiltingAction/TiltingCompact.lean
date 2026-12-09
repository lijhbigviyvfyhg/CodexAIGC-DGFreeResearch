import MaoLuTiltingAction.RegularCompact

namespace MaoLuTiltingAction
open CategoryTheory DGAlgebra
noncomputable section
variable {k : Type} [Field k]

theorem twoSidedTilting_left_compact (A : DGAlgebra.Algebra k)
    (P : MaoLuBimod.DerivedBimodule A A) (hP : MaoLuDerivedTensor.IsTwoSidedTilting A P) :
    MaoLuCompact.IsCompact.{1,1,0} ((MaoLuBimod.derivedForgetRightAction A A).obj P) :=
  dpicRepresentative_left_compact A (MaoLuDerivedTensor.tiltingClass A P hP) P
    (MaoLuDerivedTensor.tiltingClass_val A P hP).symm

theorem strictTwoSidedTilting_left_compact (A : DGAlgebra.Algebra k) (M : Bimod A A)
    (hM : MaoLuDerivedTensor.IsTwoSidedTilting A ((MaoLuBimod.toDerivedBimodule A A).obj M)) :
    MaoLuCompact.IsCompact.{1,1,0} ((toDerived A).obj ((MaoLuBimod.forgetRightAction A A).obj M)) :=
  MaoLuCompact.isCompact_of_iso ((MaoLuBimod.derivedForgetRightActionFactors A A).app M)
    (twoSidedTilting_left_compact A _ hM)

end
end MaoLuTiltingAction
