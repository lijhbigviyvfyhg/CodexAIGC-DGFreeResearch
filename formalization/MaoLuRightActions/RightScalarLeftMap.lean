import MaoLuCentralBimod.BimoduleScalars

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod MaoLuTwistFaithful MaoLuCentralBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def ordinaryRightScalarMap (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S) :
    ordinaryComplex ((forgetRightAction _ _).obj P)⟶ordinaryComplex ((forgetRightAction _ _).obj P) where
  f q := ModuleCat.ofHom
    (X := (ordinaryComplex ((forgetRightAction _ _).obj P)).X q)
    (Y := (ordinaryComplex ((forgetRightAction _ _).obj P)).X q) {
      toFun := ((rightElementAction _ _ (constantElement (R := R) s)).app P).f q
      map_add' := (((rightElementAction _ _ (constantElement (R := R) s)).app P).f q).hom.map_add
      map_smul' a m := by
        change ((rightElementAction _ _ (constantElement (R := R) s)).app P).f q
          (scalarLinear ((forgetRightAction _ _).obj P) q a m)=
            scalarLinear ((forgetRightAction _ _).obj P) q a
              (((rightElementAction _ _ (constantElement (R := R) s)).app P).f q m)
        rw [right_element_component,right_element_component]
        change rightElem P q 0 q (add_zero q)
          (leftElem P 0 q q (zero_add q) (scalarElement a) m) (scalarElement s)=
            leftElem P 0 q q (zero_add q) (scalarElement a)
              (rightElem P q 0 q (add_zero q) m (scalarElement s))
        exact middleElem_assoc' P 0 q 0 q q q (zero_add q) (add_zero q)
          (by omega) (scalarElement a) m (scalarElement s) }
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact congrArg (fun z => z m) (((rightElementAction _ _ (constantElement (R := R) s)).app P).comm p q)

def rightScalarLeftMap (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S) :
    ((forgetRightAction _ _).obj P)⟶((forgetRightAction _ _).obj P) :=
  moduleMapOfOrdinary (ordinaryRightScalarMap P s)

theorem rightScalarLeftMap_hom (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S) :
    (rightScalarLeftMap P s).hom=(rightElementAction _ _ (constantElement (R := R) s)).app P := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  rfl

theorem rightScalarLeftMap_component (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S))
    (s : S) (q : ℤ) (m : P.X.X q) :
    (rightScalarLeftMap P s).hom.f q m=rightElem P q 0 q (add_zero q) m (scalarElement s) := by
  rw [rightScalarLeftMap_hom]
  exact right_element_component P q s m

theorem rightScalarLeftMap_naturality
    {P N : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)} (f : P⟶N) (s : S) :
    (forgetRightAction _ _).map f≫rightScalarLeftMap N s=
      rightScalarLeftMap P s≫(forgetRightAction _ _).map f := by
  apply Mod_.hom_ext
  change f.hom≫(rightScalarLeftMap N s).hom=(rightScalarLeftMap P s).hom≫f.hom
  rw [rightScalarLeftMap_hom,rightScalarLeftMap_hom]
  exact (rightElementAction _ _ (constantElement (R := R) s)).naturality f

end
end MaoLuRightActions
