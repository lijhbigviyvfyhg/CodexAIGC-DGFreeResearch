import MaoLuKoszulDual.ConstantComplex

namespace MaoLuKoszulDual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuExt Limits
noncomputable section
variable {R : Type} [CommRing R] (T : Type) [Ring T] [Algebra R T]

def constantUnit0 : ModuleCat.of R R ⟶ (constantComplex (R:=R) T).X 0 :=
  ModuleCat.ofHom {
    toFun r := ⟨algebraMap R T r,by intro h; exact (h rfl).elim⟩
    map_add' _ _ := Subtype.ext (map_add _ _ _)
    map_smul' r x := by
      apply Subtype.ext
      change algebraMap R T (r*x)=r • algebraMap R T x
      rw [map_mul,Algebra.smul_def] }

def constantUnit : 𝟙_ (Complex R) ⟶ constantComplex (R:=R) T :=
  mkHomFromSingle (constantUnit0 T) (by intro q _; rw [constantComplex_d,comp_zero])

theorem constantUnit_component :
    (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ≫ (constantUnit (R:=R) T).f 0=
      constantUnit0 T := by
  rw [constantUnit,mkHomFromSingle_f,Iso.inv_hom_id_assoc]

def constantMulLinear (i j q : ℤ) (h : i+j=q) :
    zeroPiece (R:=R) T i →ₗ[R] zeroPiece (R:=R) T j →ₗ[R] zeroPiece (R:=R) T q where
  toFun x := {
    toFun y := ⟨x.val*y.val,by
      intro hq
      by_cases hi : i=0
      · by_cases hj : j=0
        · exact (hq (by omega)).elim
        · rw [y.property hj,mul_zero]
      · rw [x.property hi,zero_mul]⟩
    map_add' _ _ := Subtype.ext (mul_add _ _ _)
    map_smul' r y := Subtype.ext (mul_smul_comm _ _ _) }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (add_mul _ _ _)
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    exact Subtype.ext (smul_mul_assoc _ _ _)

def constantMul (i j q : ℤ) (h : i+j=q) :
    (constantComplex (R:=R) T).X i ⊗ (constantComplex (R:=R) T).X j ⟶
      (constantComplex (R:=R) T).X q :=
  ModuleCat.ofHom (TensorProduct.lift (constantMulLinear T i j q h))

theorem constantMul_val (i j q : ℤ) (h : i+j=q)
    (x : zeroPiece (R:=R) T i) (y : zeroPiece (R:=R) T j) :
    (constantMul T i j q h (x ⊗ₜ[R] y)).val=x.val*y.val := rfl

def constantProduct : GradedProduct (constantComplex (R:=R) T) where
  unit := constantUnit T
  component := constantMul T
  comm_d i j q h := by simp only [constantComplex_d,comp_zero,zero_comp,
    MonoidalPreadditive.zero_whiskerRight,MonoidalPreadditive.whiskerLeft_zero,smul_zero,add_zero]
  left_unit j := by
    rw [constantUnit_component]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [ModuleCat.comp_apply,ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,constantMul_val]
    change algebraMap R T 1*x.val=x.val
    rw [map_one,one_mul]
  right_unit i := by
    rw [constantUnit_component]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [ModuleCat.comp_apply,ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply,constantMul_val]
    change x.val*algebraMap R T 1=x.val
    rw [map_one,mul_one]
  assoc i j k q h := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro x y z
    apply Subtype.ext
    exact mul_assoc x.val y.val z.val

def constantAlgebra : DGAlgebra.Algebra R := (constantProduct (R:=R) T).toAlgebra

end
end MaoLuKoszulDual
