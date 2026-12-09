import MaoLuBimoduleNormalForms.RankOneModels
import MaoLuBimoduleNormalForms.ScalarActionData

namespace MaoLuBimoduleNormalForms
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuRightActions
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def regularStalkIso (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ)
    (hs : MaoLuLocalTilting.SupportedAt K p) (e : K.X p≅ModuleCat.of S S) :
    K≅(single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S) :=
  MaoLuLocalTilting.supportedAtSingleIso K p hs≪≫(single (ModuleCat S) (ComplexShape.up ℤ) p).mapIso e

theorem regularStalkIso_component (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ)
    (hs : MaoLuLocalTilting.SupportedAt K p) (e : K.X p≅ModuleCat.of S S) :
    (regularStalkIso K p hs e).hom.f p≫(singleObjXSelf (ComplexShape.up ℤ) p (ModuleCat.of S S)).hom=e.hom := by
  simp [regularStalkIso,MaoLuLocalTilting.supportedAtSingleIso,single_map_f_self,Category.assoc]

theorem regularStalkIso_apply (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ)
    (hs : MaoLuLocalTilting.SupportedAt K p) (e : K.X p≅ModuleCat.of S S) (m : K.X p) :
    (singleObjXSelf (ComplexShape.up ℤ) p (ModuleCat.of S S)).hom ((regularStalkIso K p hs e).hom.f p m)=e.hom m :=
  congrArg (fun f => f m) (regularStalkIso_component K p hs e)

theorem regularStalkIso_intertwines {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (p : ℤ) (hs : MaoLuLocalTilting.SupportedAt K p)
    (e : K.X p≅ModuleCat.of S S) (s : S) :
    D.action s≫(regularStalkIso K p hs e).hom=(regularStalkIso K p hs e).hom≫
      (scalarActionData ((single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S))
        (rankOneComponentAlgEnd D p e.toLinearEquiv)).action s := by
  apply supported_hom_ext_at p hs
  apply (cancel_mono (singleObjXSelf (ComplexShape.up ℤ) p (ModuleCat.of S S)).hom).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,scalarActionData_action]
  change (singleObjXSelf (ComplexShape.up ℤ) p (ModuleCat.of S S)).hom
    ((regularStalkIso K p hs e).hom.f p ((D.action s).f p m))=
      (singleObjXSelf (ComplexShape.up ℤ) p (ModuleCat.of S S)).hom
        (rankOneComponentAlgEnd D p e.toLinearEquiv s • (regularStalkIso K p hs e).hom.f p m)
  rw [map_smul,regularStalkIso_apply,regularStalkIso_apply]
  exact rankOneComponentAlgEnd_intertwines D p e.toLinearEquiv s m

/-- A genuine isomorphism of DG BIMODULES, including the reconstructed
possibly noninvertible right action. -/
def ordinaryRankOneStalkIso {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (p : ℤ) (hs : MaoLuLocalTilting.SupportedAt K p)
    (e : K.X p≅ModuleCat.of S S) :
    D.bimodule≅twistedStalk p (rankOneComponentAlgEnd D p e.toLinearEquiv) :=
  ordinaryBimoduleIso D _ (regularStalkIso K p hs e) (regularStalkIso_intertwines D p hs e)

def RankOneBimoduleModel.derivedTwistedStalkIso
    {P : DerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra S)} (D : RankOneBimoduleModel P) :
    P≅(toDerivedBimodule _ _).obj (twistedStalk D.degree D.endomorphism) :=
  D.derivedIso≪≫(toDerivedBimodule _ _).mapIso (ordinaryRankOneStalkIso D.action D.degree D.support D.componentIso)

variable {k : Type} [Field k]

theorem truncated3_every_tilting_twistedStalk
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) (constantAlgebra (MaoLuExt.Truncated k 3)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 3)) P) :
    ∃ p : ℤ, ∃ φ : (MaoLuExt.Truncated k 3)→ₐ[k](MaoLuExt.Truncated k 3),
      Nonempty (P≅(toDerivedBimodule _ _).obj (twistedStalk p φ)) :=
  let D := truncated3_every_tilting_rankOneModel P hP
  ⟨D.degree,D.endomorphism,⟨D.derivedTwistedStalkIso⟩⟩

theorem truncated4_every_tilting_twistedStalk
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) (constantAlgebra (MaoLuExt.Truncated k 4)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 4)) P) :
    ∃ p : ℤ, ∃ φ : (MaoLuExt.Truncated k 4)→ₐ[k](MaoLuExt.Truncated k 4),
      Nonempty (P≅(toDerivedBimodule _ _).obj (twistedStalk p φ)) :=
  let D := truncated4_every_tilting_rankOneModel P hP
  ⟨D.degree,D.endomorphism,⟨D.derivedTwistedStalkIso⟩⟩

end
end MaoLuBimoduleNormalForms
