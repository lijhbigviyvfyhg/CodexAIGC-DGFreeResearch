import MaoLuRightActions.RightScalarRing
import MaoLuTensorShift.RelativeRegularNatural

namespace MaoLuRightActions
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod MaoLuTwistFaithful MaoLuDerivedTensor
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem strictRightScalar_commute (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s t : S) :
    rightScalarLeftMap P t≫rightScalarLeftMap P s=rightScalarLeftMap P s≫rightScalarLeftMap P t := by
  let φ := strictRightScalarRingHom P
  change φ s*φ t=φ t*φ s
  exact (φ.map_mul s t).symm.trans ((congrArg φ (mul_comm s t)).trans (φ.map_mul t s))

/-- A genuine bimodule endomorphism. Right linearity uses commutativity of S;
it does not assume that arbitrary bimodules have equal left and right actions. -/
def rightScalarBimoduleMap (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S) : P⟶P where
  hom := (rightScalarLeftMap P s).hom
  left_act_hom := by
    let L := (forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra S)).obj P
    letI := L.mod
    exact IsMod_Hom.smul_hom (A := (constantAlgebra (R := R) S).X) (f := (rightScalarLeftMap P s).hom)
  right_act_hom := by
    apply tensor_hom_ext
    intro i j q hij m a
    simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerRight]
    by_cases hj : j=0
    · subst j
      have hq : q=i := by omega
      cases hq
      have ha : scalarElement (R := R) a.val=a := Subtype.ext rfl
      rw [←ha]
      change (rightScalarLeftMap P s).hom.f i
        (rightElem P i 0 i (add_zero i) m (scalarElement a.val))=
          rightElem P i 0 i (add_zero i) ((rightScalarLeftMap P s).hom.f i m) (scalarElement a.val)
      rw [←rightScalarLeftMap_component,←rightScalarLeftMap_component]
      exact congrArg (fun f => f.hom.f i m) (strictRightScalar_commute P s a.val)
    · have ha : a=0 := zeroPiece_eq_zero S j hj a
      subst a
      simp [rightElem]

def rightScalarRightMap (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S) :
    forgetLeftActionObj P⟶forgetLeftActionObj P := (forgetLeftAction _ _).map (rightScalarBimoduleMap P s)

theorem rightScalarRightMap_hom (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S) :
    (rightScalarRightMap P s).hom=(rightElementAction _ _ (constantElement (R := R) s)).app (forgetLeftActionObj P) :=
  rightScalarLeftMap_hom P s

end
end MaoLuRightActions
