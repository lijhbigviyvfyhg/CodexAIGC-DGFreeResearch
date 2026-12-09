import MaoLuDGSupport.LinearHomComplex
import DGAlgebra.TensorCochain
import MaoLuDGSupport.ComplexSymmetric

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {K L M : Complex.{u, u} R}

def complexCurryCochain (f : K ⊗ L ⟶ M) (i : ℤ) (a : K.X i) : Cochain L M i :=
  Cochain.mk fun j q hjq => ModuleCat.ofHom
    ((f.f q).hom.comp ((ιTensorObj K L i j q (by omega)).hom.comp
      (TensorProduct.mk R (K.X i) (L.X j) a)))

@[simp]
theorem complexCurryCochain_v (f : K ⊗ L ⟶ M) (i : ℤ) (a : K.X i)
    (j q : ℤ) (h : j + i = q) (b : L.X j) :
    (complexCurryCochain f i a).v j q h b =
      f.f q (ιTensorObj K L i j q (by omega) (a ⊗ₜ[R] b)) := rfl

def complexCurryComponent (f : K ⊗ L ⟶ M) (i : ℤ) : K.X i ⟶ (linearHomComplex L M).X i :=
  ModuleCat.ofHom {
    toFun := complexCurryCochain f i
    map_add' := by
      intro a b
      apply Cochain.ext
      intro j q hjq
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (f.f q).hom ((ιTensorObj K L i j q (by omega)).hom ((a + b) ⊗ₜ[R] x)) =
        (f.f q).hom ((ιTensorObj K L i j q (by omega)).hom (a ⊗ₜ[R] x)) +
          (f.f q).hom ((ιTensorObj K L i j q (by omega)).hom (b ⊗ₜ[R] x))
      rw [TensorProduct.add_tmul, map_add, map_add]
    map_smul' := by
      intro r a
      apply Cochain.ext
      intro j q hjq
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (f.f q).hom ((ιTensorObj K L i j q (by omega)).hom ((r • a) ⊗ₜ[R] x)) =
        r • (f.f q).hom ((ιTensorObj K L i j q (by omega)).hom (a ⊗ₜ[R] x))
      rw [← TensorProduct.smul_tmul', map_smul, map_smul] }

theorem complexCurryComponent_comm (f : K ⊗ L ⟶ M) (i : ℤ) :
    complexCurryComponent f i ≫ (linearHomComplex L M).d i (i + 1) =
      K.d i (i + 1) ≫ complexCurryComponent f (i + 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Cochain.ext
  intro j q hjq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  change (δ i (i + 1) (complexCurryCochain f i a)).v j q hjq b =
    (complexCurryCochain f (i + 1) (K.d i (i + 1) a)).v j q hjq b
  rw [δ_v i (i + 1) rfl _ j q hjq (j + i) (j + 1) (by omega) rfl]
  have hc := congrArg (fun g : K.X i ⊗ L.X j ⟶ M.X q => g (a ⊗ₜ[R] b))
    (congrArg (fun g : (K ⊗ L).X (j + i) ⟶ M.X q =>
      ιTensorObj K L i j (j + i) (by omega) ≫ g) (f.comm (j + i) q))
  dsimp only at hc
  rw [← Category.assoc, ← Category.assoc] at hc
  rw [ιTensorObj_d K L i j (j + i) q (by omega) (by omega),
    Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, Category.assoc] at hc
  simp only [ModuleCat.comp_apply, Units.smul_def, ModuleCat.hom_add, ModuleCat.hom_smul,
    LinearMap.add_apply, LinearMap.smul_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at hc
  simp only [ModuleCat.comp_apply, Units.smul_def, ModuleCat.hom_add, ModuleCat.hom_smul,
    LinearMap.add_apply, LinearMap.smul_apply, complexCurryCochain_v]
  erw [hc]
  rw [Int.negOnePow_succ, Units.val_neg, neg_smul]
  erw [add_neg_cancel_right]
  rfl

def complexCurry (f : K ⊗ L ⟶ M) : K ⟶ linearHomComplex L M where
  f := complexCurryComponent f
  comm' i j h := by
    change i + 1 = j at h
    subst j
    exact complexCurryComponent_comm f i

end DGAlgebra
