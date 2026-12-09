import DGAlgebra.TensorCochain

/-! Tensoring homogeneous maps in the second factor, with the Koszul sign. -/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {M N P : Complex.{u, u} R}

def tensorLeftCochain (K : Complex.{u, u} R) {n : ℤ} (f : Cochain M N n) :
    Cochain (K ⊗ M) (K ⊗ N) n :=
  Cochain.mk fun p q hpq =>
    mapBifunctorDesc (K₁ := K) (K₂ := M) (F := curriedTensor (ModuleCat R))
      (c := ComplexShape.up ℤ) fun i j hij =>
        (n * i).negOnePow • ((K.X i ◁ f.v j (j + n) rfl) ≫
          ιTensorObj K N i (j + n) q (by
            change i + j = p at hij
            omega))

@[reassoc]
theorem ι_tensorLeftCochain_v (K : Complex.{u, u} R) {n : ℤ} (f : Cochain M N n)
    (i j p q j' : ℤ) (hij : i + j = p) (hpq : p + n = q) (hj' : j + n = j') :
    ιTensorObj K M i j p hij ≫ (tensorLeftCochain K f).v p q hpq =
      (n * i).negOnePow • ((K.X i ◁ f.v j j' hj') ≫
        ιTensorObj K N i j' q (by omega)) := by
  subst j'
  simp only [tensorLeftCochain, Cochain.mk_v, ι_mapBifunctorDesc]

theorem tensorLeftCochain_ofHom (K : Complex.{u, u} R) (f : M ⟶ N) :
    tensorLeftCochain K (Cochain.ofHom f) = Cochain.ofHom (K ◁ f) := by
  apply Cochain.ext₀
  intro p
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := M) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hij
  rw [ι_tensorLeftCochain_v K _ i j p p j hij (add_zero p) (add_zero j),
    Cochain.ofHom_v, Cochain.ofHom_v]
  change (0 * i).negOnePow • ((K.X i ◁ f.f j) ≫ ιTensorObj K N i j p hij) =
    ιTensorObj K M i j p hij ≫ (mapBifunctorMap (𝟙 K) f _ _).f p
  rw [ι_mapBifunctorMap]
  simp

theorem tensorLeftCochain_add (K : Complex.{u, u} R) {n : ℤ} (f g : Cochain M N n) :
    tensorLeftCochain K (f + g) = tensorLeftCochain K f + tensorLeftCochain K g := by
  apply Cochain.ext
  intro p q hpq
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := M) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hij
  rw [ι_tensorLeftCochain_v K _ i j p q (j + n) hij hpq rfl]
  simp only [Cochain.add_v, Preadditive.comp_add]
  rw [ι_tensorLeftCochain_v K _ i j p q (j + n) hij hpq rfl,
    ι_tensorLeftCochain_v K _ i j p q (j + n) hij hpq rfl]
  simp [smul_add]

theorem tensorLeftCochain_smul (K : Complex.{u, u} R) {n : ℤ} (r : R)
    (f : Cochain M N n) : tensorLeftCochain K (r • f) = r • tensorLeftCochain K f := by
  apply Cochain.ext
  intro p q hpq
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := M) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hij
  rw [ι_tensorLeftCochain_v K _ i j p q (j + n) hij hpq rfl]
  simp only [Cochain.smul_v, Linear.comp_smul]
  rw [ι_tensorLeftCochain_v K _ i j p q (j + n) hij hpq rfl]
  simp [smul_comm r]

def tensorLeftCochainLinearMap (K M N : Complex.{u, u} R) (n : ℤ) :
    Cochain M N n →ₗ[R] Cochain (K ⊗ M) (K ⊗ N) n where
  toFun := tensorLeftCochain K
  map_add' := tensorLeftCochain_add K
  map_smul' := tensorLeftCochain_smul K

theorem tensorLeftCochain_units_smul (K : Complex.{u, u} R) {n : ℤ} (r : ℤˣ)
    (f : Cochain M N n) : tensorLeftCochain K (r • f) = r • tensorLeftCochain K f :=
  (tensorLeftCochainLinearMap K M N n).toAddMonoidHom.map_zsmul f (r : ℤ)

theorem tensorLeftCochain_comp (K : Complex.{u, u} R) {n m k : ℤ}
    (f : Cochain M N n) (g : Cochain N P m) (h : n + m = k) :
    tensorLeftCochain K (f.comp g h) =
      (tensorLeftCochain K f).comp (tensorLeftCochain K g) h := by
  apply Cochain.ext
  intro p q hpq
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := M) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hij
  change i + j = p at hij
  rw [ι_tensorLeftCochain_v K _ i j p q (j + k) hij hpq rfl,
    Cochain.comp_v f g h j (j + n) (j + k) rfl (by omega),
    Cochain.comp_v _ _ h p (p + n) q rfl (by omega), ← Category.assoc,
    ι_tensorLeftCochain_v K _ i j p (p + n) (j + n) hij rfl rfl,
    Linear.units_smul_comp, Category.assoc,
    ι_tensorLeftCochain_v K _ i (j + n) (p + n) q (j + k) (by omega) (by omega) (by omega),
    Linear.comp_units_smul, smul_smul, whiskerLeft_comp, Category.assoc]
  congr 1
  rw [← Int.negOnePow_add, ← add_mul, h]

theorem units_smul_whiskerLeft (r : ℤˣ) (X : ModuleCat.{u} R) {Y Z : ModuleCat.{u} R}
    (f : Y ⟶ Z) : X ◁ (r • f) = r • (X ◁ f) :=
  (tensorLeft X).map_units_smul r f

theorem tensorLeftCochain_δ (K : Complex.{u, u} R) {n : ℤ} (f : Cochain M N n) :
    δ n (n + 1) (tensorLeftCochain K f) = tensorLeftCochain K (δ n (n + 1) f) := by
  apply Cochain.ext
  intro p q hpq
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := M) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hij
  change i + j = p at hij
  let postPart : K.X i ⊗ M.X j ⟶ (K ⊗ N).X q :=
    (K.X i ◁ (f.v j (j + n) rfl ≫ N.d (j + n) (j + n + 1))) ≫
      ιTensorObj K N i (j + n + 1) q (by omega)
  let prePart : K.X i ⊗ M.X j ⟶ (K ⊗ N).X q :=
    (K.X i ◁ (M.d j (j + 1) ≫ f.v (j + 1) (j + n + 1) (by omega))) ≫
      ιTensorObj K N i (j + n + 1) q (by omega)
  let crossPart : K.X i ⊗ M.X j ⟶ (K ⊗ N).X q :=
    (K.d i (i + 1) ▷ M.X j) ≫ (K.X (i + 1) ◁ f.v j (j + n) rfl) ≫
      ιTensorObj K N (i + 1) (j + n) q (by omega)
  have hpost :
      ιTensorObj K M i j p hij ≫ (tensorLeftCochain K f).v p (p + n) rfl ≫
        (K ⊗ N).d (p + n) q =
      (n * i).negOnePow • (crossPart + i.negOnePow • postPart) := by
    dsimp only [postPart, crossPart]
    rw [← Category.assoc, ι_tensorLeftCochain_v K _ i j p (p + n) (j + n) hij rfl rfl,
      Linear.units_smul_comp, Category.assoc,
      ιTensorObj_d K N i (j + n) (p + n) q (by omega) (by omega),
      Preadditive.comp_add, Linear.comp_units_smul, whisker_exchange_assoc,
      ← whiskerLeft_comp_assoc]
  have hpre :
      ιTensorObj K M i j p hij ≫ (K ⊗ M).d p (p + 1) ≫
          (tensorLeftCochain K f).v (p + 1) q (by omega) =
      (n * (i + 1)).negOnePow • crossPart +
        i.negOnePow • ((n * i).negOnePow • prePart) := by
    dsimp only [prePart, crossPart]
    rw [← Category.assoc, ιTensorObj_d K M i j p (p + 1) hij rfl,
      Preadditive.add_comp, Linear.units_smul_comp, Category.assoc,
      ι_tensorLeftCochain_v K _ (i + 1) j (p + 1) q (j + n) (by omega) (by omega) rfl,
      Linear.comp_units_smul, Category.assoc,
      ι_tensorLeftCochain_v K _ i (j + 1) (p + 1) q (j + n + 1)
        (by omega) (by omega) (by omega), Linear.comp_units_smul, ← whiskerLeft_comp_assoc]
  have hdelta :
      ιTensorObj K M i j p hij ≫ (tensorLeftCochain K (δ n (n + 1) f)).v p q hpq =
      ((n + 1) * i).negOnePow • (postPart + (n + 1).negOnePow • prePart) := by
    dsimp only [postPart, prePart]
    rw [ι_tensorLeftCochain_v K _ i j p q (j + n + 1) hij hpq (by omega),
      δ_v n (n + 1) rfl f j (j + n + 1) (by omega) (j + n) (j + 1) (by omega) rfl,
      MonoidalPreadditive.whiskerLeft_add, units_smul_whiskerLeft,
      Preadditive.add_comp, Linear.units_smul_comp]
  rw [δ_v n (n + 1) rfl (tensorLeftCochain K f) p q hpq (p + n) (p + 1) (by omega) rfl,
    Preadditive.comp_add, Linear.comp_units_smul, hpost, hpre, hdelta]
  have h₁ : (n * i).negOnePow * i.negOnePow = ((n + 1) * i).negOnePow := by
    rw [← Int.negOnePow_add]
    congr 1
    ring
  have h₂ : (n + 1).negOnePow * (n * (i + 1)).negOnePow = -(n * i).negOnePow := by
    rw [← Int.negOnePow_add, show n + 1 + n * (i + 1) = n * i + (2 * n + 1) by ring,
      Int.negOnePow_add, Int.negOnePow_two_mul_add_one, mul_neg, mul_one]
  simp only [smul_add, smul_smul]
  rw [h₁, h₂, Units.neg_smul]
  rw [mul_comm i.negOnePow (n * i).negOnePow, h₁,
    mul_comm (n + 1).negOnePow ((n + 1) * i).negOnePow]
  abel

end DGAlgebra
