import MaoLuRightActions.OrdinaryActionData
import MaoLuRightActions.ConstantOpposite
import MaoLuRightActions.ConstantMiddle
import MaoLuBimod.RightModuleEquivalence

namespace MaoLuRightActions
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuTwistFaithful
open scoped Mon_Class Mod_Class
noncomputable section
set_option maxHeartbeats 1500000
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def OrdinaryActionData.opModule {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) : LeftModule (opposite (constantAlgebra (R := R) S)) :=
  (DGAlgebra.restrictScalars (constantOppositeIso (R := R) (S := S)).hom).obj D.leftModule

theorem ordinary_left_element (K : CochainComplex (ModuleCat.{0} S) ℤ) (q : ℤ)
    (s : S) (m : (restrictedComplex (R := R) K).X q) :
    (actionMap (fromOrdinaryObject (R := R) K)).f q
      (tmul (constantAlgebra (R := R) S).X (restrictedComplex (R := R) K) 0 q q (zero_add q) (scalarElement s) m)=
        s • (show K.X q from m) := by
  change actionComponent (ordinaryGradedAction K).toModule 0 q q (zero_add q) ((scalarElement s) ⊗ₜ[R] m)=_
  rw [GradedAction.actionComponent_toModule]
  change ordinaryActionComponent K 0 q q (zero_add q) ((scalarElement s) ⊗ₜ[R] m)=_
  rw [ordinaryActionComponent_zero]
  rfl

theorem OrdinaryActionData.right_element {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (q : ℤ) (s : S) (m : (restrictedComplex (R := R) K).X q) :
    (leftAsRightAction (B := constantAlgebra (R := R) S) D.opModule).f q
      (tmul (restrictedComplex (R := R) K) (constantAlgebra (R := R) S).X q 0 q (add_zero q) m (scalarElement s))=
        (D.action s).f q m := by
  erw [leftAsRight_tmul (B := constantAlgebra (R := R) S) D.opModule]
  simp only [mul_zero,Int.negOnePow_zero,one_smul]
  change leftElem (InternalModule.toBimodObj (opposite (constantAlgebra (R := R) S))
    ((DGAlgebra.restrictScalars (constantOppositeIso (R := R) (S := S)).hom).obj D.leftModule))
      0 q q (zero_add q) (scalarElement s) m=_
  rw [restrictElem]
  exact D.leftModule_element q s m

theorem OrdinaryActionData.middle {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) :
    actionMap (fromOrdinaryObject (R := R) K) ▷ (constantAlgebra (R := R) S).X ≫ leftAsRightAction (B := constantAlgebra (R := R) S) D.opModule =
      (α_ (constantAlgebra (R := R) S).X (restrictedComplex (R := R) K) (constantAlgebra (R := R) S).X).hom ≫
        (constantAlgebra (R := R) S).X ◁ leftAsRightAction (B := constantAlgebra (R := R) S) D.opModule ≫ actionMap (fromOrdinaryObject (R := R) K) := by
  apply constant_middle_of_elements (restrictedComplex (R := R) K)
  intro q a b m
  have ha : a=scalarElement a.val := Subtype.ext rfl
  have hb : b=scalarElement b.val := Subtype.ext rfl
  rw [ha,hb]
  erw [ordinary_left_element (R := R) K,D.right_element,D.right_element,ordinary_left_element (R := R) K]
  exact ((D.action b.val).f q).hom.map_smul a.val m

/-- A genuine DG bimodule, with both actions and their interchange law proved. -/
def OrdinaryActionData.bimodule {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) : Bimod (constantAlgebra (R := R) S) (constantAlgebra (R := R) S) where
  X := restrictedComplex (R := R) K
  actLeft := actionMap (fromOrdinaryObject (R := R) K)
  one_actLeft := Mod_Class.one_smul (M := (constantAlgebra (R := R) S).X) (fromOrdinaryObject (R := R) K).X
  left_assoc := Mod_Class.mul_smul (M := (constantAlgebra (R := R) S).X) (fromOrdinaryObject (R := R) K).X
  actRight := leftAsRightAction (B := constantAlgebra (R := R) S) D.opModule
  actRight_one := leftAsRight_unit D.opModule
  right_assoc := leftAsRight_assoc D.opModule
  middle_assoc := D.middle

end
end MaoLuRightActions
