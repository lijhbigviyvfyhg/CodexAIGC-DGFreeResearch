import MaoLuRightActions.RightScalarLeftMap
import MaoLuRightActions.EndRingTransport

namespace MaoLuRightActions
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod MaoLuTwistFaithful MaoLuCentralBimod
open scoped Mon_Class
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem constantElement_one : constantElement (R := R) (1 : S)=η[(constantAlgebra (R := R) S).X] := by
  change constantElement (R := R) (1 : S)=constantUnit (R := R) S
  have he : constantElement0 (R := R) (1 : S)=constantUnit0 S := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    change r • (1 : S)=algebraMap R S r
    simp only [Algebra.smul_def,mul_one]
  simp only [constantElement,constantUnit,he]

def strictRightScalarRingHom (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) :
    S→+*End ((forgetRightAction _ _).obj P) where
  toFun := rightScalarLeftMap P
  map_one' := by
    apply Mod_.hom_ext
    rw [rightScalarLeftMap_hom,constantElement_one]
    change (ρ_ P.X).inv≫P.X◁η[(constantAlgebra (R := R) S).X]≫P.actRight=𝟙 _
    rw [P.actRight_one,Iso.inv_hom_id]
  map_mul' s t := by
    apply Mod_.hom_ext
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change (rightScalarLeftMap P (s*t)).hom.f q m=
      (rightScalarLeftMap P s).hom.f q ((rightScalarLeftMap P t).hom.f q m)
    rw [rightScalarLeftMap_component,rightScalarLeftMap_component,rightScalarLeftMap_component]
    have he : mulElem (constantAlgebra (R := R) S) 0 0 0 rfl (scalarElement t) (scalarElement s)=
        scalarElement (s*t) := by
      apply Subtype.ext
      rw [constant_mulElem_val]
      exact mul_comm t s
    exact he ▸ rightElem_assoc' P q 0 0 q 0 q (add_zero q) rfl (by omega) m (scalarElement t) (scalarElement s)
  map_zero' := by
    apply Mod_.hom_ext
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rw [rightScalarLeftMap_component]
    change rightElem P q 0 q (add_zero q) m 0=0
    simp [rightElem]
  map_add' s t := by
    apply Mod_.hom_ext
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change (rightScalarLeftMap P (s+t)).hom.f q m=
      (rightScalarLeftMap P s).hom.f q m+(rightScalarLeftMap P t).hom.f q m
    rw [rightScalarLeftMap_component,rightScalarLeftMap_component,rightScalarLeftMap_component]
    have he : scalarElement (R := R) (s+t)=scalarElement s+scalarElement t := rfl
    rw [he]
    simp [rightElem]

def rightScalarLeftNat (s : S) : forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra S)⟶
    forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra S) where
  app P := rightScalarLeftMap P s
  naturality _ _ f := rightScalarLeftMap_naturality f s

end
end MaoLuRightActions
