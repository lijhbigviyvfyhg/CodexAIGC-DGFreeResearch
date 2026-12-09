import MaoLuExt.GradedProduct

namespace MaoLuExt
open MaoLuDG MaoLuResolution CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
variable {R : Type} [CommRing R]

def algebraUnit0 : ModuleCat.of R R ⟶ ModuleCat.of R (zAlgPiece R 0) :=
  ModuleCat.ofHom
    {toFun := fun r => ⟨algebraMap R (A R) r,(zDegree_nat 0 _).mpr (inDegree_scalar r)⟩
     map_add' _ _ := Subtype.ext (map_add _ _ _)
     map_smul' r s := by apply Subtype.ext; simp [Algebra.smul_def]}

def algebraUnit (D : DGData R) : 𝟙_ (DGAlgebra.Complex R) ⟶ algebraComplex D :=
  mkHomFromSingle (algebraUnit0 (R:=R)) (by
    intro k hk
    change (0 : ℤ)+1=k at hk
    subst k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    exact D.scalar_zero r)

@[simp] theorem algebraUnit_component (D : DGData R) :
    (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ≫ (algebraUnit D).f 0=algebraUnit0 := by
  rw [algebraUnit,mkHomFromSingle_f,Iso.inv_hom_id_assoc]

def algebraMulLinear (i j q : ℤ) (h : i+j=q) :
    zAlgPiece R i →ₗ[R] zAlgPiece R j →ₗ[R] zAlgPiece R q where
  toFun a :=
    {toFun := fun b => ⟨a.val*b.val,h ▸ zDegree_mul a.property b.property⟩
     map_add' b c := Subtype.ext (mul_add _ _ _)
     map_smul' r b := Subtype.ext (mul_smul_comm _ _ _)}
  map_add' a b := by
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact add_mul a.val b.val c.val
  map_smul' r a := by
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    exact smul_mul_assoc r a.val b.val

def algebraMul (i j q : ℤ) (h : i+j=q) :
    ModuleCat.of R (zAlgPiece R i) ⊗ ModuleCat.of R (zAlgPiece R j) ⟶ ModuleCat.of R (zAlgPiece R q) :=
  ModuleCat.ofHom (TensorProduct.lift (algebraMulLinear i j q h))

@[simp] theorem algebraMul_apply (i j q : ℤ) (h : i+j=q)
    (a : zAlgPiece R i) (b : zAlgPiece R j) :
    (algebraMul i j q h (a ⊗ₜ[R] b)).val=a.val*b.val := rfl

def algebraProduct (D : DGData R) : GradedProduct (algebraComplex D) where
  unit := algebraUnit D
  component := algebraMul
  comm_d i j q h := by
    subst q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    apply Subtype.ext
    have hd := D.leibniz a.val b.val
    rw [sign_zDegree a.property,Units.smul_def,smul_mul_assoc] at hd
    simpa [algebraMul,algebraMulLinear,ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply,ModuleCat.MonoidalCategory.whiskerLeft_apply,
      algebraComplex,algebraDifferential,GradedDifferential.complex,GradedDifferential.d,Units.smul_def] using hd
  left_unit j := by
    rw [algebraUnit_component]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    change algebraMap R (A R) 1*a.val=a.val
    simp
  right_unit i := by
    rw [algebraUnit_component]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    change a.val*algebraMap R (A R) 1=a.val
    simp
  assoc i j k q h := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro ab c
    refine TensorProduct.induction_on ab ?_ ?_ ?_
    · simp
    · intro a b
      apply Subtype.ext
      exact mul_assoc a.val b.val c.val
    · intro x y hx hy
      simp only [map_add,TensorProduct.add_tmul,hx,hy]

/-- The concrete Mao–Lu DG algebra as a genuine internal monoid in integer complexes. -/
def dgAlgebra (D : DGData R) : DGAlgebra.Algebra R := (algebraProduct D).toAlgebra

abbrev dgAlgebra1 (R : Type) [CommRing R] := dgAlgebra (data1 R)
abbrev dgAlgebra2 (R : Type) [CommRing R] := dgAlgebra (data2 R)

end
end MaoLuExt
