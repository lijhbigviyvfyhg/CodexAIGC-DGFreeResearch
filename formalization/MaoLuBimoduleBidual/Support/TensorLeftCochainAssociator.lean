import DGAlgebra.TensorLeftCochain
import MaoLuDGSupport.ComplexTensorTripleExt

/-! The complex tensor associator is natural for homogeneous maps in its final factor. -/

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

theorem tensorLeftCochain_associator (K L : Complex.{u,u} R) {M N : Complex.{u,u} R}
    {n : ℤ} (f : Cochain M N n) :
    (Cochain.ofHom (α_ K L M).hom).comp (tensorLeftCochain K (tensorLeftCochain L f)) (zero_add n) =
      (tensorLeftCochain (K ⊗ L) f).comp (Cochain.ofHom (α_ K L N).hom) (add_zero n) := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.ofHom_v]
  apply complexTensorTripleLeft_hom_ext K L M p
  intro i j k h
  rw [ιTensorObj_associator_hom'_assoc K L M i j k (i + j) (j + k) p rfl rfl h,
    ι_tensorLeftCochain_v K (tensorLeftCochain L f) i (j + k) p q (j + k + n) (by omega) hpq rfl]
  simp only [Linear.comp_units_smul]
  rw [← whiskerLeft_comp_assoc,
    ι_tensorLeftCochain_v L f j k (j + k) (j + k + n) (k + n) rfl rfl rfl,
    units_smul_whiskerLeft, whiskerLeft_comp]
  rw [ι_tensorLeftCochain_v_assoc (K ⊗ L) f (i + j) k p q (k + n) h hpq rfl]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc]
  have he : (ιTensorObj K L i j (i + j) rfl ▷ M.X k) ≫
        ((K ⊗ L).X (i + j) ◁ f.v k (k + n) rfl) =
      ((K.X i ⊗ L.X j) ◁ f.v k (k + n) rfl) ≫
        (ιTensorObj K L i j (i + j) rfl ▷ N.X (k + n)) :=
    (whisker_exchange (ιTensorObj K L i j (i + j) rfl) (f.v k (k + n) rfl)).symm
  rw [← Category.assoc (ιTensorObj K L i j (i + j) rfl ▷ M.X k)
        ((K ⊗ L).X (i + j) ◁ f.v k (k + n) rfl)
        (ιTensorObj (K ⊗ L) N (i + j) (k + n) q (by omega) ≫ (α_ K L N).hom.f q),
    he, Category.assoc,
    ιTensorObj_associator_hom' K L N i j (k + n) (i + j) (j + k + n) q rfl (by omega) (by omega),
    associator_naturality_right_assoc, smul_smul, mul_add, Int.negOnePow_add]

end DGAlgebra
