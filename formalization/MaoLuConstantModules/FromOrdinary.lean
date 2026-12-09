import MaoLuConstantModules.Scalars

namespace MaoLuConstantModules
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt Limits
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

abbrev restrictedComplex (K : CochainComplex (ModuleCat S) ℤ) : Complex R :=
  ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

local instance (priority := 100) restrictedComponentModule (K : CochainComplex (ModuleCat S) ℤ) (q : ℤ) :
    Module S ((restrictedComplex (R := R) K).X q) :=
  inferInstanceAs (Module S (K.X q))

def ordinaryActionLinear (K : CochainComplex (ModuleCat S) ℤ) (q : ℤ) :
    zeroPiece (R := R) S 0 →ₗ[R] (restrictedComplex (R := R) K).X q →ₗ[R]
      (restrictedComplex (R := R) K).X q where
  toFun s := {
    toFun m := s.val • m
    map_add' _ _ := smul_add _ _ _
    map_smul' r m := by
      change s.val • ((algebraMap R S r) • m)=(algebraMap R S r) • (s.val • m)
      exact smul_comm _ _ _ }
  map_add' s t := by
    apply LinearMap.ext
    intro m
    exact add_smul s.val t.val m
  map_smul' r s := by
    apply LinearMap.ext
    intro m
    change (r • s.val) • m=(algebraMap R S r) • (s.val • m)
    rw [Algebra.smul_def,mul_smul]

def ordinaryAction0 (K : CochainComplex (ModuleCat S) ℤ) (q : ℤ) :
    (constantAlgebra (R := R) S).X.X 0 ⊗ (restrictedComplex (R := R) K).X q ⟶
      (restrictedComplex (R := R) K).X q :=
  ModuleCat.ofHom (R := R)
    (X := ((constantAlgebra (R := R) S).X.X 0 ⊗
      (restrictedComplex (R := R) K).X q : ModuleCat R))
    (Y := (restrictedComplex (R := R) K).X q)
    (TensorProduct.lift (ordinaryActionLinear (R := R) K q))

theorem ordinaryAction0_apply (K : CochainComplex (ModuleCat S) ℤ) (q : ℤ)
    (a : zeroPiece (R := R) S 0) (m : (restrictedComplex (R := R) K).X q) :
    ordinaryAction0 (R := R) K q (a ⊗ₜ[R] m)=a.val • m := rfl

def ordinaryActionComponent (K : CochainComplex (ModuleCat S) ℤ)
    (i j q : ℤ) (h : i+j=q) :
    (constantAlgebra (R := R) S).X.X i ⊗ (restrictedComplex (R := R) K).X j ⟶
      (restrictedComplex (R := R) K).X q :=
  if hi : i=0 then
    (eqToHom (congrArg (fun i => (constantAlgebra (R := R) S).X.X i) hi) ▷
      (restrictedComplex (R := R) K).X j) ≫ ordinaryAction0 K j ≫
        eqToHom (congrArg (restrictedComplex (R := R) K).X (show j=q by omega))
  else 0

theorem ordinaryActionComponent_zero (K : CochainComplex (ModuleCat S) ℤ) (j : ℤ) :
    ordinaryActionComponent (R := R) K 0 j j (zero_add j)=ordinaryAction0 K j := by
  simp [ordinaryActionComponent]

theorem ordinaryActionComponent_nonzero (K : CochainComplex (ModuleCat S) ℤ)
    (i j q : ℤ) (h : i+j=q) (hi : i≠0) :
    ordinaryActionComponent (R := R) K i j q h=0 := by
  simp only [ordinaryActionComponent,dif_neg hi]

theorem constantAlgebra_d (p q : ℤ) : (constantAlgebra (R := R) S).X.d p q=0 := rfl

theorem ordinaryAction_comm_d (K : CochainComplex (ModuleCat S) ℤ)
    (i i' j t p q : ℤ) (hi' : i+1=i') (ht : j+1=t) (hij : i+j=p)
    (hpq : p+1=q) (hi'j : i'+j=q) (hit : i+t=q) :
    ordinaryActionComponent (R := R) K i j p hij ≫ (restrictedComplex K).d p q =
      ((constantAlgebra (R := R) S).X.d i i' ▷ (restrictedComplex K).X j) ≫
        ordinaryActionComponent K i' j q hi'j +
      i.negOnePow • (((constantAlgebra S).X.X i ◁ (restrictedComplex K).d j t) ≫
        ordinaryActionComponent K i t q hit) := by
  by_cases hi : i=0
  · subst i
    have hp : p=j := by omega
    cases hp
    have hu : i'=1 := by omega
    cases hu
    have hq : q=t := by omega
    cases hq
    simp only [ordinaryActionComponent_zero,constantAlgebra_d,
      MonoidalPreadditive.zero_whiskerRight,zero_comp,Int.negOnePow_zero,one_smul,zero_add]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a m
    exact (K.d j t).hom.map_smul a.val m
  · simp only [ordinaryActionComponent_nonzero K i j p hij hi,
      ordinaryActionComponent_nonzero K i t q hit hi,
      constantAlgebra_d,MonoidalPreadditive.zero_whiskerRight,
      zero_comp,comp_zero,smul_zero,add_zero]

theorem ordinaryAction_assoc (K : CochainComplex (ModuleCat S) ℤ)
    (i j p k t q : ℤ) (hij : i+j=p) (hjk : j+k=t) (hpk : p+k=q) (hit : i+t=q) :
    (actionComponent (regularModule (constantAlgebra (R := R) S)) i j p hij ▷
      (restrictedComplex K).X k) ≫ ordinaryActionComponent K p k q hpk =
      (α_ ((constantAlgebra S).X.X i) ((constantAlgebra S).X.X j)
        ((restrictedComplex K).X k)).hom ≫
        (constantAlgebra S).X.X i ◁ ordinaryActionComponent K j k t hjk ≫
          ordinaryActionComponent K i t q hit := by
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
      simp only [ordinaryActionComponent_zero]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext_threefold
      intro a b m
      exact mul_smul a.val b.val m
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

def ordinaryGradedAction (K : CochainComplex (ModuleCat S) ℤ) :
    GradedAction (constantAlgebra (R := R) S) (restrictedComplex (R := R) K) where
  component := ordinaryActionComponent K
  comm_d i j q h := ordinaryAction_comm_d K i (i+1) j (j+1) (i+j) q
    rfl rfl rfl h (by omega) (by omega)
  unit_smul j := by
    rw [ordinaryActionComponent_zero]
    have he : algebraUnitComponent (constantAlgebra (R := R) S)=constantUnit0 S :=
      constantUnit_component S
    rw [he]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    simp only [ModuleCat.comp_apply,ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,ordinaryAction0_apply]
    change (algebraMap R S 1) • m=m
    rw [map_one,one_smul]
  mul_smul i j k q h := ordinaryAction_assoc K i j (i+j) k (j+k) q rfl rfl h (by omega)

def fromOrdinaryObject (K : CochainComplex (ModuleCat S) ℤ) :
    LeftModule (constantAlgebra (R := R) S) := (ordinaryGradedAction (R := R) K).toModule

end
end MaoLuConstantModules
