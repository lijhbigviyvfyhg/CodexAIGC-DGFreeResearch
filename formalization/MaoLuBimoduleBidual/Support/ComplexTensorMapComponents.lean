import MaoLuDGSupport.ComplexTensorTripleExt

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

@[reassoc]
theorem ιTensorObj_tensorHom_f {K K' L L' : Complex.{u,u} R}
    (f : K ⟶ K') (g : L ⟶ L') (i j q : ℤ) (h : i + j = q) :
    ιTensorObj K L i j q h ≫ (f ⊗ₘ g).f q =
      (f.f i ⊗ₘ g.f j) ≫ ιTensorObj K' L' i j q h := by
  change ιTensorObj K L i j q h ≫ (mapBifunctorMap f g _ _).f q = _
  rw [ι_mapBifunctorMap]
  change (f.f i ▷ L.X j) ≫ (K'.X i ◁ g.f j) ≫ _ = _
  rw [tensorHom_def, Category.assoc]

theorem complexTensorMap_apply {K K' L L' : Complex.{u,u} R}
    (f : K ⟶ K') (g : L ⟶ L') (i j q : ℤ) (h : i + j = q)
    (x : K.X i) (y : L.X j) :
    (f ⊗ₘ g).f q (ιTensorObj K L i j q h (x ⊗ₜ[R] y)) =
      ιTensorObj K' L' i j q h (f.f i x ⊗ₜ[R] g.f j y) := by
  have he := congrArg (fun t : K.X i ⊗ L.X j ⟶ (K' ⊗ L').X q => t (x ⊗ₜ[R] y))
    (ιTensorObj_tensorHom_f f g i j q h)
  simpa only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] using he

end DGAlgebra
