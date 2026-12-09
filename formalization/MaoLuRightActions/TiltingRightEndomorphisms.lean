import MaoLuRightActions.RegularShiftCohomology
import MaoLuFiniteCells.TruncatedTiltingNormalForm

namespace MaoLuRightActions
open CategoryTheory CategoryTheory.Limits HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Nontrivial S] [Algebra k S]
local instance tiltingRightEndomorphismsCategory (T : Type) [CommRing T] : HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _

/-- Actual rank-one cohomology data of an actual bimodule, including the
vanishing of every other actual cohomology group. -/
structure RightCohomologyModel (P : Bimod (constantAlgebra (R := k) S) (constantAlgebra S)) where
  degree : ℤ
  equiv : ((ordinaryComplex ((forgetRightAction _ _).obj P)).homology degree)≃ₗ[S]S
  concentrated : ∀ q : ℤ, q≠degree → IsZero ((ordinaryComplex ((forgetRightAction _ _).obj P)).homology q)

def RightCohomologyModel.endomorphism {P : Bimod (constantAlgebra (R := k) S) (constantAlgebra S)}
    (D : RightCohomologyModel P) : S→ₐ[k]S := rightCohomologyAlgEnd P D.degree D.equiv

theorem RightCohomologyModel.intertwines {P : Bimod (constantAlgebra (R := k) S) (constantAlgebra S)}
    (D : RightCohomologyModel P) (s : S)
    (z : (ordinaryComplex ((forgetRightAction _ _).obj P)).homology D.degree) :
    D.equiv (cohomologyRightScalarRingHom P D.degree s z)=D.endomorphism s*D.equiv z :=
  rightCohomologyAlgEnd_intertwines P D.degree D.equiv s z

def rightCohomologyModelOfLeftShift (P : Bimod (constantAlgebra (R := k) S) (constantAlgebra S))
    (hleft : ∃ n : ℤ, Nonempty ((toDerived (constantAlgebra S)).obj ((forgetRightAction _ _).obj P)≅
      (((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))⟦n⟧))) :
    RightCohomologyModel P := by
  let n := Classical.choose hleft
  let e := Classical.choice (Classical.choose_spec hleft)
  let p := -n
  have e' : (toDerived (constantAlgebra S)).obj ((forgetRightAction _ _).obj P)≅
      (((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))⟦-p⟧) := by
    simpa only [p,neg_neg] using e
  exact ⟨p,(regularShift_cohomologyIso ((forgetRightAction _ _).obj P) p e').toLinearEquiv,
    regularShift_cohomology_concentrated ((forgetRightAction _ _).obj P) p e'⟩

def truncated3_tilting_rightCohomologyModel
    (P : Bimod (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) (constantAlgebra (MaoLuExt.Truncated k 3)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 3)) ((toDerivedBimodule _ _).obj P)) :
    RightCohomologyModel P := by
  apply rightCohomologyModelOfLeftShift P
  obtain ⟨n,⟨e⟩⟩ := MaoLuFiniteCells.truncated3_tilting_DG_normal_form ((toDerivedBimodule _ _).obj P) hP
  exact ⟨n,⟨((derivedForgetRightActionFactors _ _).app P).symm≪≫e⟩⟩

def truncated4_tilting_rightCohomologyModel
    (P : Bimod (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) (constantAlgebra (MaoLuExt.Truncated k 4)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 4)) ((toDerivedBimodule _ _).obj P)) :
    RightCohomologyModel P := by
  apply rightCohomologyModelOfLeftShift P
  obtain ⟨n,⟨e⟩⟩ := MaoLuFiniteCells.truncated4_tilting_DG_normal_form ((toDerivedBimodule _ _).obj P) hP
  exact ⟨n,⟨((derivedForgetRightActionFactors _ _).app P).symm≪≫e⟩⟩

end
end MaoLuRightActions
