import MaoLuBimoduleNormalForms.ComponentActions
import MaoLuBimoduleNormalForms.CohomologyTransport

namespace MaoLuBimoduleNormalForms
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuRightActions
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

structure RankOneBimoduleModel (P : DerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra S))
    extends ConcentratedBimoduleModel P where
  componentIso : complex.X degree≅ModuleCat.of S S

def RankOneBimoduleModel.endomorphism {P : DerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra S)}
    (D : RankOneBimoduleModel P) : S→ₐ[R]S :=
  rankOneComponentAlgEnd D.action D.degree D.componentIso.toLinearEquiv

def rankOneBimoduleModelOfCohomology
    (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (p : ℤ)
    (hP : ∀ q : ℤ, q≠p → IsZero ((ordinaryComplex ((forgetRightAction _ _).obj P)).homology q))
    (e : (ordinaryComplex ((forgetRightAction _ _).obj P)).homology p≃ₗ[S]S) :
    RankOneBimoduleModel ((toDerivedBimodule _ _).obj P) where
  toConcentratedBimoduleModel := concentratedBimoduleModelOfCohomology P p hP
  componentIso := concentratedComponentIso _ p hP e

def RankOneBimoduleModel.transport
    {P N : DerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra S)}
    (D : RankOneBimoduleModel N) (e : P≅N) : RankOneBimoduleModel P where
  toConcentratedBimoduleModel := D.toConcentratedBimoduleModel.transport e
  componentIso := D.componentIso

variable {k : Type} [Field k]

def truncated3_strict_tilting_rankOneModel
    (P : Bimod (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) (constantAlgebra (MaoLuExt.Truncated k 3)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 3)) ((toDerivedBimodule _ _).obj P)) :
    RankOneBimoduleModel ((toDerivedBimodule _ _).obj P) :=
  let D := truncated3_tilting_rightCohomologyModel P hP
  rankOneBimoduleModelOfCohomology P D.degree D.concentrated D.equiv

def truncated4_strict_tilting_rankOneModel
    (P : Bimod (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) (constantAlgebra (MaoLuExt.Truncated k 4)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 4)) ((toDerivedBimodule _ _).obj P)) :
    RankOneBimoduleModel ((toDerivedBimodule _ _).obj P) :=
  let D := truncated4_tilting_rightCohomologyModel P hP
  rankOneBimoduleModelOfCohomology P D.degree D.concentrated D.equiv

def truncated3_every_tilting_rankOneModel
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) (constantAlgebra (MaoLuExt.Truncated k 3)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 3)) P) : RankOneBimoduleModel P := by
  let A := constantAlgebra (R := k) (MaoLuExt.Truncated k 3)
  let L := toDerivedBimodule A A
  letI : L.EssSurj := Localization.essSurj L (bimoduleQuasiIsomorphisms A A)
  let M := L.objPreimage P
  let e := L.objObjPreimageIso P
  exact (truncated3_strict_tilting_rankOneModel M (twoSidedTilting_of_iso e hP)).transport e.symm

def truncated4_every_tilting_rankOneModel
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) (constantAlgebra (MaoLuExt.Truncated k 4)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 4)) P) : RankOneBimoduleModel P := by
  let A := constantAlgebra (R := k) (MaoLuExt.Truncated k 4)
  let L := toDerivedBimodule A A
  letI : L.EssSurj := Localization.essSurj L (bimoduleQuasiIsomorphisms A A)
  let M := L.objPreimage P
  let e := L.objObjPreimageIso P
  exact (truncated4_strict_tilting_rankOneModel M (twoSidedTilting_of_iso e hP)).transport e.symm

end
end MaoLuBimoduleNormalForms
