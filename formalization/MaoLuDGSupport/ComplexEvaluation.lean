import MaoLuDGSupport.LinearHomComplex
import DGAlgebra.TensorCochain

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def cochainComponentEvaluation (L M : Complex.{u, u} R) (i j q : ℤ) (h : i + j = q) :
    (linearHomComplex L M).X i ⊗ L.X j ⟶ M.X q :=
  ModuleCat.ofHom (TensorProduct.lift {
    toFun := fun z : Cochain L M i => (z.v j q (by omega)).hom
    map_add' := by intro f g; rfl
    map_smul' := by intro r f; rfl })

@[simp]
theorem cochainComponentEvaluation_apply (L M : Complex.{u, u} R)
    (i j q : ℤ) (h : i + j = q) (z : Cochain L M i) (b : L.X j) :
    cochainComponentEvaluation L M i j q h (z ⊗ₜ[R] b) = z.v j q (by omega) b := rfl

def complexEvaluationComponent (L M : Complex.{u, u} R) (q : ℤ) :
    (linearHomComplex L M ⊗ L).X q ⟶ M.X q :=
  mapBifunctorDesc (K₁ := linearHomComplex L M) (K₂ := L)
    (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
      (fun i j h => cochainComponentEvaluation L M i j q h)

@[reassoc (attr := simp)]
theorem ι_complexEvaluationComponent (L M : Complex.{u, u} R)
    (i j q : ℤ) (h : i + j = q) :
    ιTensorObj (linearHomComplex L M) L i j q h ≫ complexEvaluationComponent L M q =
      cochainComponentEvaluation L M i j q h := by
  simp only [complexEvaluationComponent, ι_mapBifunctorDesc]

theorem complexEvaluationComponent_comm (L M : Complex.{u, u} R) (p : ℤ) :
    complexEvaluationComponent L M p ≫ M.d p (p + 1) =
      (linearHomComplex L M ⊗ L).d p (p + 1) ≫ complexEvaluationComponent L M (p + 1) := by
  apply mapBifunctor.hom_ext (K₁ := linearHomComplex L M) (K₂ := L)
    (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
  intro i j h
  change i + j = p at h
  subst p
  rw [ι_complexEvaluationComponent_assoc]
  change cochainComponentEvaluation L M i j (i + j) rfl ≫ M.d (i + j) (i + j + 1) =
    (ιTensorObj (linearHomComplex L M) L i j (i + j) rfl ≫
      (linearHomComplex L M ⊗ L).d (i + j) (i + j + 1)) ≫
        complexEvaluationComponent L M (i + j + 1)
  rw [ιTensorObj_d _ _ i j (i + j) (i + j + 1) rfl rfl,
    Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, Category.assoc,
    ι_complexEvaluationComponent, ι_complexEvaluationComponent]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro z b
  change M.d (i + j) (i + j + 1) (z.v j (i + j) (by omega) b) =
    (δ i (i + 1) z).v j (i + j + 1) (by omega) b +
      i.negOnePow • z.v (j + 1) (i + j + 1) (by omega) (L.d j (j + 1) b)
  rw [δ_v i (i + 1) rfl z j (i + j + 1) (by omega) (i + j) (j + 1) (by omega) rfl]
  change M.d (i + j) (i + j + 1) (z.v j (i + j) (by omega) b) =
    (M.d (i + j) (i + j + 1) (z.v j (i + j) (by omega) b) +
      (i + 1).negOnePow • z.v (j + 1) (i + j + 1) (by omega) (L.d j (j + 1) b)) +
        i.negOnePow • z.v (j + 1) (i + j + 1) (by omega) (L.d j (j + 1) b)
  rw [Int.negOnePow_succ, Units.neg_smul]
  abel

def complexEvaluation (L M : Complex.{u, u} R) : linearHomComplex L M ⊗ L ⟶ M where
  f := complexEvaluationComponent L M
  comm' i j h := by
    change i + 1 = j at h
    subst j
    exact complexEvaluationComponent_comm L M i

end DGAlgebra
