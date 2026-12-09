import DGAlgebra.TensorCochain
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! The signed interchange of two unbounded cochain-complex tensor factors. -/

universe u
set_option maxHeartbeats 1500000
open CategoryTheory MonoidalCategory HomologicalComplex BraidedCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def complexKoszulBraidingComponent (K L : Complex.{u, u} R) (q : ℤ) :
    (K ⊗ L).X q ⟶ (L ⊗ K).X q :=
  mapBifunctorDesc (K₁ := K) (K₂ := L) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ) fun i j hij =>
      (i * j).negOnePow • ((β_ (K.X i) (L.X j)).hom ≫ ιTensorObj L K j i q (by
        change i + j = q at hij
        omega))

@[reassoc (attr := simp)]
theorem ι_complexKoszulBraidingComponent (K L : Complex.{u, u} R) (i j q : ℤ)
    (h : i + j = q) :
    ιTensorObj K L i j q h ≫ complexKoszulBraidingComponent K L q =
      (i * j).negOnePow • ((β_ (K.X i) (L.X j)).hom ≫ ιTensorObj L K j i q (by omega)) := by
  simp only [complexKoszulBraidingComponent, ι_mapBifunctorDesc]

def complexKoszulBraidingHom (K L : Complex.{u, u} R) : K ⊗ L ⟶ L ⊗ K where
  f := complexKoszulBraidingComponent K L
  comm' p q hpq := by
    change p + 1 = q at hpq
    subst q
    apply mapBifunctor.hom_ext (K₁ := K) (K₂ := L) (F := curriedTensor (ModuleCat R))
      (c := ComplexShape.up ℤ)
    intro i j hij
    change i + j = p at hij
    rw [← Category.assoc, ← Category.assoc, ι_complexKoszulBraidingComponent,
      ιTensorObj_d K L i j p (p + 1) hij rfl,
      Linear.units_smul_comp, Category.assoc,
      ιTensorObj_d L K j i p (p + 1) (by omega) rfl]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.units_smul_comp,
      Linear.comp_units_smul, smul_add, smul_smul, Category.assoc,
      ι_complexKoszulBraidingComponent]
    rw [← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc]
    have hsK : (i * j).negOnePow * j.negOnePow = ((i + 1) * j).negOnePow := by
      rw [add_mul, one_mul, Int.negOnePow_add]
    have hsL : i.negOnePow * (i * (j + 1)).negOnePow = (i * j).negOnePow := by
      rw [mul_add, mul_one, Int.negOnePow_add]
      calc
        _ = (i * j).negOnePow * (i.negOnePow * i.negOnePow) := by ac_rfl
        _ = _ := by rw [Int.units_mul_self, mul_one]
    rw [hsK, hsL]
    exact add_comm _ _

@[reassoc (attr := simp)]
theorem ι_complexKoszulBraidingHom (K L : Complex.{u, u} R) (i j q : ℤ)
    (h : i + j = q) :
    ιTensorObj K L i j q h ≫ (complexKoszulBraidingHom K L).f q =
      (i * j).negOnePow • ((β_ (K.X i) (L.X j)).hom ≫ ιTensorObj L K j i q (by omega)) :=
  ι_complexKoszulBraidingComponent K L i j q h

theorem complexKoszulBraidingHom_comp (K L : Complex.{u, u} R) :
    complexKoszulBraidingHom K L ≫ complexKoszulBraidingHom L K = 𝟙 (K ⊗ L) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := L) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hij
  change i + j = q at hij
  change ιTensorObj K L i j q hij ≫
      (complexKoszulBraidingComponent K L q ≫ complexKoszulBraidingComponent L K q) =
    ιTensorObj K L i j q hij ≫ 𝟙 _
  rw [← Category.assoc, ι_complexKoszulBraidingComponent, Linear.units_smul_comp,
    Category.assoc, ι_complexKoszulBraidingComponent, Linear.comp_units_smul,
    smul_smul, mul_comm j i, Int.units_mul_self, one_smul,
    SymmetricCategory.symmetry_assoc, Category.comp_id]

def complexKoszulBraidingIso (K L : Complex.{u, u} R) : K ⊗ L ≅ L ⊗ K where
  hom := complexKoszulBraidingHom K L
  inv := complexKoszulBraidingHom L K
  hom_inv_id := complexKoszulBraidingHom_comp K L
  inv_hom_id := complexKoszulBraidingHom_comp L K

@[reassoc]
theorem complexKoszulBraiding_naturality {K K' L L' : Complex.{u, u} R}
    (f : K ⟶ K') (g : L ⟶ L') :
    (f ⊗ₘ g) ≫ complexKoszulBraidingHom K' L' =
      complexKoszulBraidingHom K L ≫ (g ⊗ₘ f) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := L) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hij
  change i + j = q at hij
  change ιTensorObj K L i j q hij ≫
      ((mapBifunctorMap f g _ _).f q ≫ complexKoszulBraidingComponent K' L' q) =
    ιTensorObj K L i j q hij ≫
      (complexKoszulBraidingComponent K L q ≫ (mapBifunctorMap g f _ _).f q)
  simp only [ι_mapBifunctorMap_assoc, ι_complexKoszulBraidingComponent,
    ι_complexKoszulBraidingComponent_assoc, Linear.units_smul_comp,
    Linear.comp_units_smul, Category.assoc]
  rw [ι_mapBifunctorMap]
  change (i * j).negOnePow • (f.f i ▷ L.X j ≫ K'.X i ◁ g.f j ≫
      (β_ (K'.X i) (L'.X j)).hom ≫ ιTensorObj L' K' j i q (by omega)) =
    (i * j).negOnePow • ((β_ (K.X i) (L.X j)).hom ≫
      g.f j ▷ K.X i ≫ L'.X j ◁ f.f i ≫ ιTensorObj L' K' j i q (by omega))
  congr 1
  rw [← tensorHom_def_assoc, ← tensorHom_def_assoc, braiding_naturality_assoc]

end DGAlgebra
