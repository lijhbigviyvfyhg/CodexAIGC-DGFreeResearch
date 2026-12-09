import MaoLuScalarSupport.ComplexClosedEvaluation

universe u
open CategoryTheory MonoidalCategory MonoidalClosed HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

theorem complexLeftUncurry_source {M M' T N : Complex.{u,u} R}
    (f : M' ⟶ M) (g : T ⟶ linearHomComplex M N) :
    complexLeftUncurry (g ≫ linearHomPrecomp f N) = f ▷ T ≫ complexLeftUncurry g := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply mapBifunctor.hom_ext (K₁ := M') (K₂ := T)
    (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
  intro i j h
  simp only [HomologicalComplex.comp_f]
  rw [ιTensorObj_whiskerRight_f_assoc]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m t
  change (complexLeftUncurry (g ≫ linearHomPrecomp f N)).f q
    (ιTensorObj M' T i j q h (m ⊗ₜ[R] t)) =
      (complexLeftUncurry g).f q (ιTensorObj M T i j q h (f.f i m ⊗ₜ[R] t))
  rw [complexLeftUncurry_apply, complexLeftUncurry_apply]
  change (i * j).negOnePow • ((Cochain.ofHom f).comp (g.f j t) (zero_add j)).v i q
    (by omega) m = _
  rw [Cochain.comp_v _ _ (zero_add j) i i q (add_zero i) (by omega), Cochain.ofHom_v]
  rfl

theorem complexClosed_precomp {M M' : Complex.{u,u} R} (f : M' ⟶ M) (N : Complex.{u,u} R) :
    (MonoidalClosed.pre f).app N = linearHomPrecomp f N := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, ← complexLeftUncurry_eq_uncurry]
  rw [← Category.id_comp (linearHomPrecomp f N), complexLeftUncurry_source,
    complexLeftUncurry_eq_uncurry]
  erw [MonoidalClosed.uncurry_id_eq_ev M N]

end DGAlgebra
