import MaoLuRightActions.RightScalarRing

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod MaoLuTwistFaithful
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem rightScalarLeftMap_smul (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S))
    (r : R) (s : S) : rightScalarLeftMap P (r • s)=r • rightScalarLeftMap P s := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change (rightScalarLeftMap P (r • s)).hom.f q m=r • (rightScalarLeftMap P s).hom.f q m
  rw [rightScalarLeftMap_component,rightScalarLeftMap_component]
  have he : scalarElement (R := R) (r • s)=r • scalarElement s := rfl
  rw [he]
  simp [rightElem]

theorem rightScalarLeftMap_algebraMap (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (r : R) :
    rightScalarLeftMap P (algebraMap R S r)=r • 𝟙 ((forgetRightAction _ _).obj P) := by
  have he : algebraMap R S r=r • (1 : S) := by simp only [Algebra.smul_def,mul_one]
  rw [he,rightScalarLeftMap_smul]
  have h : rightScalarLeftMap P 1=𝟙 ((forgetRightAction _ _).obj P) := (strictRightScalarRingHom P).map_one
  rw [h]

end
end MaoLuRightActions
