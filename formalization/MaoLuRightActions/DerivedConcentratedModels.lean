import MaoLuRightActions.ConcentratedBimoduleModels

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuDerivedTensor
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def ConcentratedBimoduleModel.transport
    {P N : DerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra S)}
    (D : ConcentratedBimoduleModel N) (e : P≅N) : ConcentratedBimoduleModel P where
  degree := D.degree
  complex := D.complex
  action := D.action
  support := D.support
  derivedIso := e≪≫D.derivedIso

variable {k : Type} [Field k]

theorem twoSidedTilting_of_iso {A : DGAlgebra.Algebra k} {P N : DerivedBimodule A A}
    (e : P≅N) (hN : IsTwoSidedTilting A N) : IsTwoSidedTilting A P := by
  apply (derivedPicard_iff_tilting A P).mp
  rw [congr_toSkeleton_of_iso e]
  exact (derivedPicard_iff_tilting A N).mpr hN

def truncated3_every_tilting_concentratedModel
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) (constantAlgebra (MaoLuExt.Truncated k 3)))
    (hP : IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 3)) P) : ConcentratedBimoduleModel P := by
  let A := constantAlgebra (R := k) (MaoLuExt.Truncated k 3)
  let L := toDerivedBimodule A A
  letI : L.EssSurj := Localization.essSurj L (bimoduleQuasiIsomorphisms A A)
  let M := L.objPreimage P
  let e := L.objObjPreimageIso P
  exact (truncated3_tilting_concentratedModel M (twoSidedTilting_of_iso e hP)).transport e.symm

def truncated4_every_tilting_concentratedModel
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) (constantAlgebra (MaoLuExt.Truncated k 4)))
    (hP : IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 4)) P) : ConcentratedBimoduleModel P := by
  let A := constantAlgebra (R := k) (MaoLuExt.Truncated k 4)
  let L := toDerivedBimodule A A
  letI : L.EssSurj := Localization.essSurj L (bimoduleQuasiIsomorphisms A A)
  let M := L.objPreimage P
  let e := L.objObjPreimageIso P
  exact (truncated4_tilting_concentratedModel M (twoSidedTilting_of_iso e hP)).transport e.symm

end
end MaoLuRightActions
