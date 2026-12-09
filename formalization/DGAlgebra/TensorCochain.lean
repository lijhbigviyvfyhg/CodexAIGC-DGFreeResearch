import DGAlgebra.ModuleHomotopy
import DGAlgebra.ModuleTensor

/-! Tensoring homogeneous cochains on the right, retaining their degrees. -/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {K L P : Complex.{u, u} R}

theorem ιTensorObj_d (K S : Complex.{u, u} R) (i j p q : ℤ)
    (hip : i + j = p) (hpq : p + 1 = q) :
    ιTensorObj K S i j p hip ≫ (K ⊗ S).d p q =
      (K.d i (i + 1) ▷ S.X j) ≫ ιTensorObj K S (i + 1) j q (by omega) +
      i.negOnePow • ((K.X i ◁ S.d j (j + 1)) ≫
        ιTensorObj K S i (j + 1) q (by omega)) := by
  change ιTensorObj K S i j p hip ≫
    (mapBifunctor K S (curriedTensor (ModuleCat R)) (ComplexShape.up ℤ)).d p q = _
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq K S (curriedTensor (ModuleCat R)) (ComplexShape.up ℤ)
      (i₁ := i) (i₁' := i + 1) (by simp) j q (by change (i + 1) + j = q; omega),
    mapBifunctor.d₂_eq K S (curriedTensor (ModuleCat R)) (ComplexShape.up ℤ)
      i (i₂ := j) (i₂' := j + 1) (by simp) q (by change i + (j + 1) = q; omega)]
  simp

def tensorRightCochain {n : ℤ} (f : Cochain K L n) (S : Complex.{u, u} R) :
    Cochain (K ⊗ S) (L ⊗ S) n :=
  Cochain.mk fun p q hpq =>
    mapBifunctorDesc (K₁ := K) (K₂ := S) (F := curriedTensor (ModuleCat R))
      (c := ComplexShape.up ℤ) fun i j hij =>
        (f.v i (i + n) rfl ▷ S.X j) ≫ ιTensorObj L S (i + n) j q (by
          change i + j = p at hij
          omega)

@[reassoc]
theorem ι_tensorRightCochain_v {n : ℤ} (f : Cochain K L n) (S : Complex.{u, u} R)
    (i j p q i' : ℤ) (hip : i + j = p) (hpq : p + n = q) (hi' : i + n = i') :
    ιTensorObj K S i j p hip ≫ (tensorRightCochain f S).v p q hpq =
      (f.v i i' hi' ▷ S.X j) ≫ ιTensorObj L S i' j q (by omega) := by
  subst i'
  simp only [tensorRightCochain, Cochain.mk_v, ι_mapBifunctorDesc]

theorem tensorRightCochain_ofHom (f : K ⟶ L) (S : Complex.{u, u} R) :
    tensorRightCochain (Cochain.ofHom f) S = Cochain.ofHom (f ▷ S) := by
  apply Cochain.ext₀
  intro p
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := S) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hip
  rw [ι_tensorRightCochain_v _ _ i j p p i hip (add_zero p) (add_zero i),
    Cochain.ofHom_v, Cochain.ofHom_v]
  change (f.f i ▷ S.X j) ≫ ιTensorObj L S i j p hip =
    ιTensorObj K S i j p hip ≫ (mapBifunctorMap f (𝟙 S) _ _).f p
  rw [ι_mapBifunctorMap]
  simp

@[simp] theorem tensorRightCochain_zero (S : Complex.{u, u} R) (n : ℤ) :
    tensorRightCochain (0 : Cochain K L n) S = 0 := by
  apply Cochain.ext
  intro p q hpq
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := S) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hip
  rw [ι_tensorRightCochain_v _ _ i j p q (i + n) hip hpq rfl]
  simp

theorem tensorRightCochain_add {n : ℤ} (f g : Cochain K L n) (S : Complex.{u, u} R) :
    tensorRightCochain (f + g) S = tensorRightCochain f S + tensorRightCochain g S := by
  apply Cochain.ext
  intro p q hpq
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := S) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hip
  rw [ι_tensorRightCochain_v _ _ i j p q (i + n) hip hpq rfl]
  simp only [Cochain.add_v, Preadditive.comp_add]
  rw [ι_tensorRightCochain_v _ _ i j p q (i + n) hip hpq rfl,
    ι_tensorRightCochain_v _ _ i j p q (i + n) hip hpq rfl]
  simp

theorem tensorRightCochain_smul {n : ℤ} (r : R) (f : Cochain K L n)
    (S : Complex.{u, u} R) :
    tensorRightCochain (r • f) S = r • tensorRightCochain f S := by
  apply Cochain.ext
  intro p q hpq
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := S) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hip
  rw [ι_tensorRightCochain_v _ _ i j p q (i + n) hip hpq rfl]
  simp only [Cochain.smul_v, Linear.comp_smul]
  rw [ι_tensorRightCochain_v _ _ i j p q (i + n) hip hpq rfl]
  simp

def tensorRightCochainLinearMap (K L S : Complex.{u, u} R) (n : ℤ) :
    Cochain K L n →ₗ[R] Cochain (K ⊗ S) (L ⊗ S) n where
  toFun f := tensorRightCochain f S
  map_add' f g := tensorRightCochain_add f g S
  map_smul' r f := tensorRightCochain_smul r f S

theorem tensorRightCochain_units_smul {n : ℤ} (r : ℤˣ) (f : Cochain K L n)
    (S : Complex.{u, u} R) :
    tensorRightCochain (r • f) S = r • tensorRightCochain f S := by
  exact (tensorRightCochainLinearMap K L S n).toAddMonoidHom.map_zsmul f (r : ℤ)

theorem tensorRightCochain_comp {n m k : ℤ} (f : Cochain K L n) (g : Cochain L P m)
    (h : n + m = k) (S : Complex.{u, u} R) :
    tensorRightCochain (f.comp g h) S =
      (tensorRightCochain f S).comp (tensorRightCochain g S) h := by
  apply Cochain.ext
  intro p q hpq
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := S) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hip
  change i + j = p at hip
  rw [ι_tensorRightCochain_v _ _ i j p q (i + k) hip hpq rfl,
    Cochain.comp_v f g h i (i + n) (i + k) rfl (by omega),
    Cochain.comp_v _ _ h p (p + n) q rfl (by omega), ← Category.assoc,
    ι_tensorRightCochain_v _ _ i j p (p + n) (i + n) hip rfl rfl,
    Category.assoc,
    ι_tensorRightCochain_v _ _ (i + n) j (p + n) q (i + k) (by omega) (by omega)
      (by omega), comp_whiskerRight, Category.assoc]

theorem units_smul_whiskerRight (r : ℤˣ) {X Y : ModuleCat.{u} R}
    (f : X ⟶ Y) (Z : ModuleCat.{u} R) :
    (r • f) ▷ Z = r • (f ▷ Z) :=
  (tensorRight Z).map_units_smul r f

/-- Tensoring in the first factor is a map of Hom complexes.
The terms involving the second-factor differential cancel with their Koszul signs. -/
theorem tensorRightCochain_δ {n : ℤ} (f : Cochain K L n) (S : Complex.{u, u} R) :
    δ n (n + 1) (tensorRightCochain f S) = tensorRightCochain (δ n (n + 1) f) S := by
  apply Cochain.ext
  intro p q hpq
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := S) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hip
  change i + j = p at hip
  let postPart : K.X i ⊗ S.X j ⟶ (L ⊗ S).X q :=
    ((f.v i (i + n) rfl ≫ L.d (i + n) (i + n + 1)) ▷ S.X j) ≫
      ιTensorObj L S (i + n + 1) j q (by omega)
  let prePart : K.X i ⊗ S.X j ⟶ (L ⊗ S).X q :=
    ((K.d i (i + 1) ≫ f.v (i + 1) (i + n + 1) (by omega)) ▷ S.X j) ≫
      ιTensorObj L S (i + n + 1) j q (by omega)
  let crossPart : K.X i ⊗ S.X j ⟶ (L ⊗ S).X q :=
    (K.X i ◁ S.d j (j + 1)) ≫ (f.v i (i + n) rfl ▷ S.X (j + 1)) ≫
      ιTensorObj L S (i + n) (j + 1) q (by omega)
  have hpost :
      ιTensorObj K S i j p hip ≫ (tensorRightCochain f S).v p (p + n) rfl ≫
          (L ⊗ S).d (p + n) q = postPart + (i + n).negOnePow • crossPart := by
    dsimp only [postPart, crossPart]
    rw [← Category.assoc,
      ι_tensorRightCochain_v _ _ i j p (p + n) (i + n) hip rfl rfl,
      Category.assoc, ιTensorObj_d L S (i + n) j (p + n) q (by omega) (by omega),
      Preadditive.comp_add, Linear.comp_units_smul,
      ← comp_whiskerRight_assoc, ← whisker_exchange_assoc]
  have hpre :
      ιTensorObj K S i j p hip ≫ (K ⊗ S).d p (p + 1) ≫
          (tensorRightCochain f S).v (p + 1) q (by omega) =
        prePart + i.negOnePow • crossPart := by
    dsimp only [prePart, crossPart]
    rw [← Category.assoc, ιTensorObj_d K S i j p (p + 1) hip rfl,
      Preadditive.add_comp, Linear.units_smul_comp, Category.assoc,
      ι_tensorRightCochain_v _ _ (i + 1) j (p + 1) q (i + n + 1)
        (by omega) (by omega) (by omega), Category.assoc,
      ι_tensorRightCochain_v _ _ i (j + 1) (p + 1) q (i + n)
        (by omega) (by omega) rfl, ← comp_whiskerRight_assoc]
  have hdelta :
      ιTensorObj K S i j p hip ≫ (tensorRightCochain (δ n (n + 1) f) S).v p q hpq =
        postPart + (n + 1).negOnePow • prePart := by
    dsimp only [postPart, prePart]
    rw [ι_tensorRightCochain_v _ _ i j p q (i + n + 1) hip hpq (by omega),
      δ_v n (n + 1) rfl f i (i + n + 1) (by omega) (i + n) (i + 1) (by omega) rfl,
      MonoidalPreadditive.add_whiskerRight, units_smul_whiskerRight,
      Preadditive.add_comp, Linear.units_smul_comp]
  rw [δ_v n (n + 1) rfl (tensorRightCochain f S) p q hpq (p + n) (p + 1)
      (by omega) rfl, Preadditive.comp_add, Linear.comp_units_smul,
    hpost, hpre, hdelta]
  have hsign : (i + n).negOnePow = - ((n + 1).negOnePow * i.negOnePow) := by
    simp [Int.negOnePow_add, mul_comm]
  rw [hsign, Units.neg_smul, smul_add, smul_smul]
  abel

end DGAlgebra
