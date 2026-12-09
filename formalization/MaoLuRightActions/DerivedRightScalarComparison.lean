import MaoLuRightActions.DerivedRightScalar
import MaoLuRightActions.RightScalarBase

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod MaoLuTwistFaithful
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem derivedRightScalar_strict_intertwines
    (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S) :
    derivedRightScalarRingHom ((toDerivedBimodule _ _).obj P) s≫
      (derivedForgetRightActionFactors _ _).hom.app P=
      (derivedForgetRightActionFactors _ _).hom.app P≫
        (toDerived (constantAlgebra S)).map (rightScalarLeftMap P s) := by
  have h := congrArg (fun τ => τ.app P) (derivedRightScalar_precomp (R := R) s)
  change derivedRightScalarRingHom ((toDerivedBimodule _ _).obj P) s=
    (derivedForgetRightActionFactors _ _).hom.app P≫
      (toDerived (constantAlgebra S)).map (rightScalarLeftMap P s)≫
        (derivedForgetRightActionFactors _ _).inv.app P at h
  rw [h,Category.assoc,Category.assoc,Iso.inv_hom_id_app]
  simp only [Functor.comp_obj,Category.comp_id]

theorem derivedRightScalar_iso_intertwines
    {P N : DerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra S)} (e : P≅N) (s : S) :
    derivedRightScalarRingHom P s≫(derivedForgetRightAction _ _).map e.hom=
      (derivedForgetRightAction _ _).map e.hom≫derivedRightScalarRingHom N s :=
  ((derivedRightScalarNatRingHom (R := R) (S := S) s).naturality e.hom).symm

end
end MaoLuRightActions
