import MaoLuRightActions.TruncatedBimodules
import MaoLuRightActions.OrdinaryStalks
import MaoLuRightActions.TiltingRightEndomorphisms

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- An actual one-degree complex with its actual commuting right action and
an isomorphism in the actual derived bimodule category. -/
structure ConcentratedBimoduleModel (P : DerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra S)) where
  degree : ℤ
  complex : CochainComplex (ModuleCat.{0} S) ℤ
  action : OrdinaryActionData (R := R) complex
  support : MaoLuLocalTilting.SupportedAt complex degree
  derivedIso : P≅(toDerivedBimodule _ _).obj action.bimodule

def concentratedBimoduleModelOfCohomology
    (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (p : ℤ)
    (hP : ∀ q : ℤ, q≠p → IsZero ((ordinaryComplex ((forgetRightAction _ _).obj P)).homology q)) :
    ConcentratedBimoduleModel ((toDerivedBimodule _ _).obj P) where
  degree := p
  complex := ((ordinaryComplex ((forgetRightAction _ _).obj P)).truncLE p).truncGE p
  action := ((originalOrdinaryAction P).truncLE p).truncGE p
  support := doubleTrunc_supportedAt _ p
  derivedIso := (toDerivedBimodule _ _).mapIso (originalOrdinaryBimoduleIso P).symm≪≫
    (originalOrdinaryAction P).concentratedDerivedIso p hP

variable {k : Type} [Field k]

def truncated3_tilting_concentratedModel
    (P : Bimod (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) (constantAlgebra (MaoLuExt.Truncated k 3)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 3)) ((toDerivedBimodule _ _).obj P)) :
    ConcentratedBimoduleModel ((toDerivedBimodule _ _).obj P) :=
  let D := truncated3_tilting_rightCohomologyModel P hP
  concentratedBimoduleModelOfCohomology P D.degree D.concentrated

def truncated4_tilting_concentratedModel
    (P : Bimod (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) (constantAlgebra (MaoLuExt.Truncated k 4)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 4)) ((toDerivedBimodule _ _).obj P)) :
    ConcentratedBimoduleModel ((toDerivedBimodule _ _).obj P) :=
  let D := truncated4_tilting_rightCohomologyModel P hP
  concentratedBimoduleModelOfCohomology P D.degree D.concentrated

end
end MaoLuRightActions
