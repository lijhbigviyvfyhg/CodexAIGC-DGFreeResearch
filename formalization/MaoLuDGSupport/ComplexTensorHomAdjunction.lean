import MaoLuDGSupport.ComplexCurry
import MaoLuDGSupport.ComplexEvaluation
import Mathlib.CategoryTheory.Adjunction.Limits

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {K L M : Complex.{u, u} R}

def complexUncurry (g : K ⟶ linearHomComplex L M) : K ⊗ L ⟶ M :=
  (g ▷ L) ≫ complexEvaluation L M

@[reassoc]
theorem ι_complexUncurry (g : K ⟶ linearHomComplex L M)
    (i j q : ℤ) (h : i + j = q) :
    ιTensorObj K L i j q h ≫ (complexUncurry g).f q =
      (g.f i ▷ L.X j) ≫ cochainComponentEvaluation L M i j q h := by
  change ιTensorObj K L i j q h ≫
    ((g ▷ L).f q ≫ complexEvaluationComponent L M q) = _
  rw [ιTensorObj_whiskerRight_f_assoc, ι_complexEvaluationComponent]

theorem complexUncurry_apply (g : K ⟶ linearHomComplex L M)
    (i j q : ℤ) (h : i + j = q) (a : K.X i) (b : L.X j) :
    (complexUncurry g).f q (ιTensorObj K L i j q h (a ⊗ₜ[R] b)) =
      (g.f i a).v j q (by omega) b := by
  have he := congrArg (fun t : K.X i ⊗ L.X j ⟶ M.X q => t (a ⊗ₜ[R] b))
    (ι_complexUncurry g i j q h)
  simpa only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    cochainComponentEvaluation_apply] using he

theorem complexCurry_uncurry (g : K ⟶ linearHomComplex L M) :
    complexCurry (complexUncurry g) = g := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Cochain.ext
  intro j q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  change (complexUncurry g).f q (ιTensorObj K L i j q (by omega) (a ⊗ₜ[R] b)) = _
  exact complexUncurry_apply g i j q (by omega) a b

theorem complexUncurry_curry (f : K ⊗ L ⟶ M) : complexUncurry (complexCurry f) = f := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := L)
    (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
  intro i j h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  change (complexUncurry (complexCurry f)).f q (ιTensorObj K L i j q h (a ⊗ₜ[R] b)) = _
  rw [complexUncurry_apply]
  rfl

def complexTensorHomEquiv (K L M : Complex.{u, u} R) :
    (K ⊗ L ⟶ M) ≃ (K ⟶ linearHomComplex L M) where
  toFun := complexCurry
  invFun := complexUncurry
  left_inv := complexUncurry_curry
  right_inv := complexCurry_uncurry

theorem complexCurry_postcomp (f : K ⊗ L ⟶ M) {N : Complex.{u, u} R} (g : M ⟶ N) :
    complexCurry (f ≫ g) = complexCurry f ≫ linearHomPostcomp L g := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Cochain.ext
  intro j q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  change g.f q (f.f q (ιTensorObj K L i j q (by omega) (a ⊗ₜ[R] b))) =
    ((complexCurryCochain f i a).comp (Cochain.ofHom g) (add_zero i)).v j q h b
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  rfl

def complexTensorRightHomAdjunction (L : Complex.{u, u} R) :
    tensorRight L ⊣ linearHomCovariant L :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun K M => complexTensorHomEquiv K L M
    homEquiv_naturality_left_symm := by
      intro K' K M f g
      change ((f ≫ g) ▷ L) ≫ complexEvaluation L M =
        (f ▷ L) ≫ ((g ▷ L) ≫ complexEvaluation L M)
      rw [comp_whiskerRight, Category.assoc]
    homEquiv_naturality_right := by
      intro K M N f g
      exact complexCurry_postcomp f g }

end DGAlgebra
