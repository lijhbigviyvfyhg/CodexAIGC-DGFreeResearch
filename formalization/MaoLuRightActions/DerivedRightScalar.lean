import MaoLuRightActions.RightScalarRing
import MaoLuRightActions.LocalizationEndRings

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod MaoLuTwistFaithful MaoLuCentralBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def strictRightScalarNatRingHom : S→+*End (forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra S)) where
  toFun := rightScalarLeftNat
  map_one' := by
    apply NatTrans.ext
    funext P
    exact (strictRightScalarRingHom P).map_one
  map_mul' s t := by
    apply NatTrans.ext
    funext P
    exact (strictRightScalarRingHom P).map_mul s t
  map_zero' := by
    apply NatTrans.ext
    funext P
    exact (strictRightScalarRingHom P).map_zero
  map_add' s t := by
    apply NatTrans.ext
    funext P
    exact (strictRightScalarRingHom P).map_add s t

def derivedRightScalarNatRingHom : S→+*End
    (derivedForgetRightAction (constantAlgebra (R := R) S) (constantAlgebra S)) := by
  let A := constantAlgebra (R := R) S
  let L := toDerivedBimodule A A
  let W := bimoduleQuasiIsomorphisms A A
  let F := derivedForgetRightAction A A
  let η := derivedForgetRightActionFactors A A
  let H := (Functor.whiskeringRight (Bimod A A) (LeftModule A) (Derived A)).obj (toDerived A)
  letI : H.Additive := {
    map_add := by
      intro F G α β
      apply NatTrans.ext
      funext P
      exact (toDerived A).map_add }
  exact (localizationEndEquiv L W F).symm.toRingHom.comp
    ((isoEndRingEquiv η.symm).toRingHom.comp
      ((functorEndRingHom H (forgetRightAction A A)).comp strictRightScalarNatRingHom))

def derivedRightScalarRingHom
    (P : DerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra S)) :
    S→+*End ((derivedForgetRightAction _ _).obj P) :=
  (evaluationEndRingHom (derivedForgetRightAction _ _) P).comp derivedRightScalarNatRingHom

theorem derivedRightScalar_precomp (s : S) :
    Functor.whiskerLeft (toDerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra S))
      (derivedRightScalarNatRingHom (R := R) (S := S) s)=
      (derivedForgetRightActionFactors (constantAlgebra S) (constantAlgebra S)).hom≫
        Functor.whiskerRight (rightScalarLeftNat s) (toDerived (constantAlgebra S))≫
          (derivedForgetRightActionFactors (constantAlgebra S) (constantAlgebra S)).inv := by
  exact localizationEndEquiv_lift (toDerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra S))
    (bimoduleQuasiIsomorphisms (constantAlgebra S) (constantAlgebra S))
    (derivedForgetRightAction (constantAlgebra S) (constantAlgebra S)) _

end
end MaoLuRightActions
