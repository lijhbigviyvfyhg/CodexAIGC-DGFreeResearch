import MaoLuExt.Algebra

namespace MaoLuExt
open MaoLuDG MaoLuResolution CategoryTheory MonoidalCategory HomologicalComplex
open CategoryTheory.Limits
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R} {n : ℕ}

@[simp] theorem dg_algebraUnitComponent (D : DGData R) :
    DGAlgebra.algebraUnitComponent (dgAlgebra D)=algebraUnit0 := algebraUnit_component D

@[reassoc] theorem algebra_actionComponent (D : DGData R) (i j q : ℤ) (h : i+j=q) :
    DGAlgebra.actionComponent (DGAlgebra.regularModule (dgAlgebra D)) i j q h=algebraMul i j q h :=
  (algebraProduct D).ι_multiplication i j q h

def vectorActionLinear (i j q : ℤ) (h : i+j=q) :
    zAlgPiece R i →ₗ[R] zVectorPiece R n j →ₗ[R] zVectorPiece R n q where
  toFun a :=
    {toFun := fun v => ⟨a.val • v.val,h ▸ zVector_smul a.property v.property⟩
     map_add' _ _ := Subtype.ext (smul_add _ _ _)
     map_smul' _ _ := Subtype.ext (smul_comm _ _ _)}
  map_add' a b := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact add_smul a.val b.val v.val
  map_smul' r a := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact smul_assoc r a.val v.val

def vectorAction (i j q : ℤ) (h : i+j=q) :
    ModuleCat.of R (zAlgPiece R i) ⊗ ModuleCat.of R (zVectorPiece R n j) ⟶
      ModuleCat.of R (zVectorPiece R n q) :=
  ModuleCat.ofHom (TensorProduct.lift (vectorActionLinear i j q h))

def vectorGradedAction (S : FiniteSemiFree D n) : DGAlgebra.GradedAction (dgAlgebra D) (vectorComplex S) where
  component := vectorAction
  comm_d i j q h := by
    subst q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a v
    apply Subtype.ext
    have hd := S.leibniz a.val v.val
    rw [sign_zDegree a.property,Units.smul_def,smul_assoc] at hd
    simpa [vectorAction,vectorActionLinear,ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,ModuleCat.MonoidalCategory.whiskerLeft_apply,
      vectorComplex,vectorDifferential,dgAlgebra,GradedProduct.toAlgebra,
      algebraComplex,algebraDifferential,GradedDifferential.complex,GradedDifferential.d,Units.smul_def] using hd
  unit_smul j := by
    change (λ_ _).inv ≫ (_ ▷ _) ≫ _=_
    rw [dg_algebraUnitComponent]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change algebraMap R (A R) 1 • v.val=v.val
    simp
  mul_smul i j k q h := by
    rw [algebra_actionComponent]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro ab v
    refine TensorProduct.induction_on ab ?_ ?_ ?_
    · simp
    · intro a b
      apply Subtype.ext
      exact mul_smul a.val b.val v.val
    · intro x y hx hy
      simp only [map_add,TensorProduct.add_tmul,hx,hy]

/-- The previously constructed concrete semi-free DG module in the established DG category. -/
def vectorModule (S : FiniteSemiFree D n) : DGAlgebra.LeftModule (dgAlgebra D) :=
  (vectorGradedAction S).toModule

@[reassoc] theorem vector_actionComponent (S : FiniteSemiFree D n)
    (i j q : ℤ) (h : i+j=q) :
    DGAlgebra.actionComponent (vectorModule S) i j q h=vectorAction i j q h :=
  DGAlgebra.GradedAction.actionComponent_toModule _ i j q h

theorem augmentation_zDegree {q : ℤ} {a : A R} (ha : ZDegree q a) (hq : q≠0) : augmentation R a=0 := by
  by_cases hn : q<0
  · rw [ha.2 hn,map_zero]
  · exact augmentation_positive ha.1 (by omega)

def trivialPiece (R : Type) [CommRing R] (q : ℤ) : Submodule R R where
  carrier := {r | q≠0 → r=0}
  zero_mem' _ := rfl
  add_mem' hx hy h := by rw [hx h,hy h,add_zero]
  smul_mem' _ _ hx h := by rw [hx h,smul_zero]

def trivialDifferential (R : Type) [CommRing R] : GradedDifferential R (trivialPiece R) where
  delta := 0
  square _ := rfl
  degree _ _ _ := (trivialPiece R _).zero_mem

abbrev trivialComplex (R : Type) [CommRing R] := (trivialDifferential R).complex

def trivialActionLinear (i j q : ℤ) (h : i+j=q) :
    zAlgPiece R i →ₗ[R] trivialPiece R j →ₗ[R] trivialPiece R q where
  toFun a :=
    {toFun := fun r => ⟨augmentation R a.val*r.val,by
       intro hq
       by_cases hi : i=0
       · rw [r.property (by omega),mul_zero]
       · rw [augmentation_zDegree a.property hi,zero_mul]⟩
     map_add' _ _ := Subtype.ext (mul_add _ _ _)
     map_smul' r s := by apply Subtype.ext; simp [mul_left_comm]}
  map_add' a b := by ext r; simp [add_mul]
  map_smul' r a := by ext s; simp [mul_assoc]

def trivialAction (i j q : ℤ) (h : i+j=q) :
    ModuleCat.of R (zAlgPiece R i) ⊗ ModuleCat.of R (trivialPiece R j) ⟶
      ModuleCat.of R (trivialPiece R q) :=
  ModuleCat.ofHom (TensorProduct.lift (trivialActionLinear i j q h))

@[simp] theorem trivialComplex_d (p q : ℤ) : (trivialComplex R).d p q=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  apply Subtype.ext
  dsimp [trivialComplex,GradedDifferential.complex,GradedDifferential.d]
  split <;> rfl

set_option maxHeartbeats 200000 in
def trivialGradedAction (D : DGData R) : DGAlgebra.GradedAction (dgAlgebra D) (trivialComplex R) where
  component := trivialAction (R:=R)
  comm_d i j q h := by
    subst q
    rw [trivialComplex_d (R:=R) (i+j) (i+j+1),trivialComplex_d (R:=R) j (j+1)]
    simp only [comp_zero,MonoidalPreadditive.whiskerLeft_zero,zero_comp,smul_zero,add_zero]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a r
    apply Subtype.ext
    change 0=(trivialAction (R:=R) (i+1) j (i+j+1) (by omega)
      (((dgAlgebra D).X.d i (i+1) ▷ ModuleCat.of R (trivialPiece R j)) (a ⊗ₜ[R] r))).val
    have hw : (((dgAlgebra D).X.d i (i+1) ▷ ModuleCat.of R (trivialPiece R j)) (a ⊗ₜ[R] r))=
        ((dgAlgebra D).X.d i (i+1) a) ⊗ₜ[R] r := rfl
    rw [hw]
    change 0=((TensorProduct.lift (trivialActionLinear (R:=R) (i+1) j (i+j+1) (by omega)))
      (((dgAlgebra D).X.d i (i+1) a) ⊗ₜ[R] r)).val
    rw [TensorProduct.lift.tmul]
    change 0=augmentation R (((algebraComplex D).d i (i+1) a).val)*r.val
    rw [algebraComplex_d,augmentation_d,zero_mul]
  unit_smul j := by
    change (λ_ _).inv ≫ (_ ▷ _) ≫ _=_
    rw [dg_algebraUnitComponent]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    change augmentation R (algebraMap R (A R) 1)*r.val=r.val
    simp
  mul_smul i j k q h := by
    rw [algebra_actionComponent]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro ab r
    refine TensorProduct.induction_on ab ?_ ?_ ?_
    · simp
    · intro a b
      apply Subtype.ext
      change augmentation R (a.val*b.val)*r.val=augmentation R a.val*(augmentation R b.val*r.val)
      rw [map_mul,mul_assoc]
    · intro x y hx hy
      simp only [map_add,TensorProduct.add_tmul,hx,hy]

def trivialModule (D : DGData R) : DGAlgebra.LeftModule (dgAlgebra D) := (trivialGradedAction D).toModule

@[reassoc] theorem trivial_actionComponent (D : DGData R) (i j q : ℤ) (h : i+j=q) :
    DGAlgebra.actionComponent (trivialModule D) i j q h=trivialAction i j q h :=
  DGAlgebra.GradedAction.actionComponent_toModule _ i j q h

end
end MaoLuExt
