import MaoLuRightActions.OrdinaryBimodule
import MaoLuRightActions.ConstantMorphisms

namespace MaoLuRightActions
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuTwistFaithful
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def restrictedOrdinaryMap {K L : CochainComplex (ModuleCat.{0} S) ℤ} (f : K⟶L) :
    restrictedComplex (R := R) K⟶restrictedComplex (R := R) L :=
  ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex (ComplexShape.up ℤ)).map f

def ordinaryBimoduleMap {K L : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (E : OrdinaryActionData (R := R) L) (f : K⟶L)
    (hf : ∀ s : S, D.action s≫f=f≫E.action s) : D.bimodule⟶E.bimodule where
  hom := restrictedOrdinaryMap f
  left_act_hom := by
    apply tensor_hom_ext
    intro i j q hij a m
    by_cases hi : i=0
    · subst i
      have hq : q=j := by omega
      cases hq
      simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerLeft]
      change f.f j ((actionMap (fromOrdinaryObject (R := R) K)).f j
        (tmul (constantAlgebra (R := R) S).X (restrictedComplex (R := R) K) 0 j j (zero_add j) a m))=
          (actionMap (fromOrdinaryObject (R := R) L)).f j
            (tmul (constantAlgebra (R := R) S).X (restrictedComplex (R := R) L) 0 j j (zero_add j) a (f.f j m))
      have ha : a=scalarElement a.val := Subtype.ext rfl
      rw [ha,ordinary_left_element,ordinary_left_element]
      exact (f.f j).hom.map_smul a.val m
    · have ha : a=0 := zeroPiece_eq_zero S i hi a
      subst a
      simp
  right_act_hom := by
    apply tensor_hom_ext
    intro i j q hij m a
    by_cases hj : j=0
    · subst j
      have hq : q=i := by omega
      cases hq
      simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerRight]
      change f.f i ((leftAsRightAction (B := constantAlgebra (R := R) S) D.opModule).f i
        (tmul (restrictedComplex (R := R) K) (constantAlgebra (R := R) S).X i 0 i (add_zero i) m a))=
          (leftAsRightAction (B := constantAlgebra (R := R) S) E.opModule).f i
            (tmul (restrictedComplex (R := R) L) (constantAlgebra (R := R) S).X i 0 i (add_zero i) (f.f i m) a)
      have ha : a=scalarElement a.val := Subtype.ext rfl
      rw [ha,D.right_element,E.right_element]
      exact congrArg (fun h => h.f i m) (hf a.val)
    · have ha : a=0 := zeroPiece_eq_zero S j hj a
      subst a
      simp

theorem ordinaryBimoduleMap_quasiIso {K L : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (E : OrdinaryActionData (R := R) L) (f : K⟶L)
    (hf : ∀ s : S, D.action s≫f=f≫E.action s) (hq : QuasiIso f) :
    QuasiIso (ordinaryBimoduleMap D E f hf).hom := by
  letI : QuasiIso f := hq
  change QuasiIso (((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex (ComplexShape.up ℤ)).map f)
  infer_instance

def originalOrdinaryAction (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) :
    OrdinaryActionData (R := R) (ordinaryComplex ((forgetRightAction _ _).obj P)) :=
  ⟨ordinaryRightScalarRingHom P,ordinaryRightScalar_base P⟩

def originalOrdinaryUnderlyingIso (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) :
    (originalOrdinaryAction P).bimodule.X≅P.X := by
  change restrictedComplex (R := R) (ordinaryComplex
    ((forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)).obj P))≅P.X
  exact ordinaryForgetIso (R := R) (S := S)
    ((forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)).obj P)

/-- Recovery of the original actual bimodule, checking both actions. -/
def originalOrdinaryBimoduleIso (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) :
    (originalOrdinaryAction P).bimodule≅P :=
  Bimod.isoOfIso (P := (originalOrdinaryAction P).bimodule) (Q := P)
    (originalOrdinaryUnderlyingIso P) (by
    apply constant_left_hom_of_elements (S := S)
    intro q a m
    have ha : a=scalarElement a.val := Subtype.ext rfl
    rw [ha]
    change (actionMap (fromOrdinaryObject (R := R) (ordinaryComplex ((forgetRightAction _ _).obj P)))).f q
      (tmul _ _ 0 q q (zero_add q) (scalarElement a.val) m)=
        scalarLinear ((forgetRightAction _ _).obj P) q a.val m
    exact ordinary_left_element (R := R) _ q a.val m) (by
    apply constant_right_hom_of_elements (S := S)
    intro q a m
    have ha : a=scalarElement a.val := Subtype.ext rfl
    rw [ha]
    change (leftAsRightAction (B := constantAlgebra (R := R) S) (originalOrdinaryAction P).opModule).f q
      (tmul _ _ q 0 q (add_zero q) m (scalarElement a.val))=
        P.actRight.f q (tmul P.X (constantAlgebra (R := R) S).X q 0 q (add_zero q) m (scalarElement a.val))
    erw [(originalOrdinaryAction P).right_element q a.val m]
    exact rightScalarLeftMap_component P a.val q m)

end
end MaoLuRightActions
