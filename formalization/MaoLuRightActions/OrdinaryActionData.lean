import MaoLuRightActions.CohomologyScalars
import MaoLuConstantModules.FromOrdinary

namespace MaoLuRightActions
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuTwistFaithful
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

local instance actionRestrictedModule (K : CochainComplex (ModuleCat.{0} S) ℤ) (q : ℤ) :
    Module S ((restrictedComplex (R := R) K).X q) := inferInstanceAs (Module S (K.X q))

/-- A genuine commuting right action on an ordinary left-module complex.
The base compatibility records the actual balanced base-ring action. -/
structure OrdinaryActionData (K : CochainComplex (ModuleCat.{0} S) ℤ) where
  action : S →+* End K
  base : ∀ r : R, action (algebraMap R S r) = (algebraMap R S r) • 𝟙 K

def OrdinaryActionData.linear {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (q : ℤ) :
    zeroPiece (R := R) S 0 →ₗ[R] (restrictedComplex (R := R) K).X q →ₗ[R]
      (restrictedComplex (R := R) K).X q where
  toFun s := {
    toFun m := (D.action s.val).f q m
    map_add' x y := ((D.action s.val).f q).hom.map_add x y
    map_smul' r m := by
      change (D.action s.val).f q ((algebraMap R S r) • m) =
        (algebraMap R S r) • (D.action s.val).f q m
      exact ((D.action s.val).f q).hom.map_smul _ _ }
  map_add' s t := by
    apply LinearMap.ext
    intro m
    exact congrArg (fun f : End K => f.f q m) (D.action.map_add s.val t.val)
  map_smul' r s := by
    apply LinearMap.ext
    intro m
    change (D.action (r • s.val)).f q m = (algebraMap R S r) • (D.action s.val).f q m
    rw [Algebra.smul_def,D.action.map_mul,D.base]
    rfl

def OrdinaryActionData.componentZero {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (q : ℤ) :
    (constantAlgebra (R := R) S).X.X 0 ⊗ (restrictedComplex (R := R) K).X q ⟶
      (restrictedComplex (R := R) K).X q :=
  ModuleCat.ofHom (R := R)
    (X := ((constantAlgebra (R := R) S).X.X 0 ⊗ (restrictedComplex (R := R) K).X q : ModuleCat R))
    (Y := (restrictedComplex (R := R) K).X q) (TensorProduct.lift (D.linear q))

theorem OrdinaryActionData.componentZero_apply {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (q : ℤ) (a : zeroPiece (R := R) S 0)
    (m : (restrictedComplex (R := R) K).X q) :
    D.componentZero q (a ⊗ₜ[R] m) = (D.action a.val).f q m := rfl

def OrdinaryActionData.component {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (i j q : ℤ) (h : i+j=q) :
    (constantAlgebra (R := R) S).X.X i ⊗ (restrictedComplex (R := R) K).X j ⟶
      (restrictedComplex (R := R) K).X q :=
  if hi : i=0 then
    (eqToHom (congrArg (fun i => (constantAlgebra (R := R) S).X.X i) hi) ▷
      (restrictedComplex (R := R) K).X j) ≫ D.componentZero j ≫
        eqToHom (congrArg (restrictedComplex (R := R) K).X (show j=q by omega))
  else 0

theorem OrdinaryActionData.component_zero {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (j : ℤ) :
    D.component 0 j j (zero_add j)=D.componentZero j := by simp [component]

theorem OrdinaryActionData.component_nonzero {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (i j q : ℤ) (h : i+j=q) (hi : i≠0) :
    D.component i j q h=0 := by simp only [component,dif_neg hi]

theorem OrdinaryActionData.component_comm_d {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K)
    (i i' j t p q : ℤ) (hi' : i+1=i') (ht : j+1=t) (hij : i+j=p)
    (hpq : p+1=q) (hi'j : i'+j=q) (hit : i+t=q) :
    D.component i j p hij ≫ (restrictedComplex K).d p q =
      ((constantAlgebra (R := R) S).X.d i i' ▷ (restrictedComplex K).X j) ≫ D.component i' j q hi'j +
      i.negOnePow • (((constantAlgebra S).X.X i ◁ (restrictedComplex K).d j t) ≫ D.component i t q hit) := by
  by_cases hi : i=0
  · subst i
    have hp : p=j := by omega
    cases hp
    have hu : i'=1 := by omega
    cases hu
    have hq : q=t := by omega
    cases hq
    simp only [component_zero,constantAlgebra_d,MonoidalPreadditive.zero_whiskerRight,
      zero_comp,Int.negOnePow_zero,one_smul,zero_add]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a m
    exact congrArg (fun f => f m) ((D.action a.val).comm j t)
  · simp only [component_nonzero D i j p hij hi,component_nonzero D i t q hit hi,
      constantAlgebra_d,MonoidalPreadditive.zero_whiskerRight,zero_comp,comp_zero,smul_zero,add_zero]

theorem OrdinaryActionData.component_assoc {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K)
    (i j p k t q : ℤ) (hij : i+j=p) (hjk : j+k=t) (hpk : p+k=q) (hit : i+t=q) :
    (actionComponent (regularModule (constantAlgebra (R := R) S)) i j p hij ▷
      (restrictedComplex K).X k) ≫ D.component p k q hpk =
      (α_ ((constantAlgebra S).X.X i) ((constantAlgebra S).X.X j) ((restrictedComplex K).X k)).hom ≫
        (constantAlgebra S).X.X i ◁ D.component j k t hjk ≫ D.component i t q hit := by
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j
      have hp : p=0 := by omega
      cases hp
      have ht : t=k := by omega
      cases ht
      have hq : q=k := by omega
      cases hq
      rw [constantRegular_component]
      simp only [component_zero]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext_threefold
      intro a b m
      change (D.action (a.val*b.val)).f k m = (D.action a.val).f k ((D.action b.val).f k m)
      exact congrArg (fun f : End K => f.f k m) (D.action.map_mul a.val b.val)
    · apply ModuleCat.hom_ext
      apply TensorProduct.ext_threefold
      intro a b m
      have hb : b=0 := zeroPiece_eq_zero S j hj b
      subst b
      simp
  · apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro a b m
    have ha : a=0 := zeroPiece_eq_zero S i hi a
    subst a
    simp

def OrdinaryActionData.gradedAction {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) : GradedAction (constantAlgebra (R := R) S) (restrictedComplex (R := R) K) where
  component := D.component
  comm_d i j q h := D.component_comm_d i (i+1) j (j+1) (i+j) q rfl rfl rfl h (by omega) (by omega)
  unit_smul j := by
    rw [component_zero]
    have he : algebraUnitComponent (constantAlgebra (R := R) S)=constantUnit0 S := constantUnit_component S
    rw [he]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    simp only [ModuleCat.comp_apply,ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,componentZero_apply]
    change (D.action (algebraMap R S 1)).f j m=m
    rw [map_one,D.action.map_one]
    rfl
  mul_smul i j k q h := D.component_assoc i j (i+j) k (j+k) q rfl rfl h (by omega)

def OrdinaryActionData.leftModule {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) : LeftModule (constantAlgebra (R := R) S) := D.gradedAction.toModule

theorem OrdinaryActionData.leftModule_element {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (q : ℤ) (s : S) (m : (restrictedComplex (R := R) K).X q) :
    (actionMap D.leftModule).f q
      (MaoLuBimod.tmul (constantAlgebra (R := R) S).X (restrictedComplex K) 0 q q (zero_add q) (scalarElement s) m)=
      (D.action s).f q m := by
  change actionComponent D.gradedAction.toModule 0 q q (zero_add q) ((scalarElement s) ⊗ₜ[R] m)=_
  rw [GradedAction.actionComponent_toModule]
  change D.component 0 q q (zero_add q) ((scalarElement s) ⊗ₜ[R] m)=_
  rw [component_zero]
  rfl

end
end MaoLuRightActions
