import MaoLuScalarSupport.ModuleTensorCurryComponents
import DGAlgebra.ModuleCochainComponents

universe u
open CategoryTheory MonoidalCategory HomologicalComplex BraidedCategory
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A} {T : Complex.{u,u} R}

def moduleTensorCurry (f : InternalModule.rightTensor M T ⟶ N) : T ⟶ moduleHomComplex M N where
  f j := ModuleCat.ofHom (((complexLeftCurry f.hom).f j).hom.codRestrict
    (aLinearCochains M N j) (fun t => isALinear_complexLeftCurry f j t))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    have h := congrArg (fun g : T.X i ⟶ (linearHomComplex M.X N.X).X j => g t)
      ((complexLeftCurry f.hom).comm i j)
    exact h

@[reassoc]
theorem moduleTensorCurry_inclusion (f : InternalModule.rightTensor M T ⟶ N) :
    moduleTensorCurry f ≫ moduleHomComplexInclusion M N = complexLeftCurry f.hom := rfl

def complexLeftUncurry {K L P : Complex.{u,u} R} (g : L ⟶ linearHomComplex K P) : K ⊗ L ⟶ P :=
  (β_ K L).hom ≫ complexUncurry g

theorem complexLeftCurry_uncurry {K L P : Complex.{u,u} R} (g : L ⟶ linearHomComplex K P) :
    complexLeftCurry (complexLeftUncurry g) = g := by
  unfold complexLeftCurry complexLeftUncurry
  rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, complexCurry_uncurry]

theorem complexLeftUncurry_curry {K L P : Complex.{u,u} R} (f : K ⊗ L ⟶ P) :
    complexLeftUncurry (complexLeftCurry f) = f := by
  unfold complexLeftCurry complexLeftUncurry
  rw [complexUncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

theorem complexLeftUncurry_apply {K L P : Complex.{u,u} R} (g : L ⟶ linearHomComplex K P)
    (i j q : ℤ) (h : i + j = q) (m : K.X i) (t : L.X j) :
    (complexLeftUncurry g).f q (ιTensorObj K L i j q h (m ⊗ₜ[R] t)) =
      (i * j).negOnePow • (g.f j t).v i q (by omega) m := by
  change (complexUncurry g).f q ((β_ K L).hom.f q (ιTensorObj K L i j q h (m ⊗ₜ[R] t))) = _
  rw [complexBraiding_apply]
  simp only [Units.smul_def, map_zsmul]
  rw [complexUncurry_apply]

theorem aLinearCochain_action_apply {n : ℤ} (s : aLinearCochains M N n)
    (i p q : ℤ) (h : i + p + n = q) (a : A.X.X i) (m : M.X.X p) :
    s.val.v (i + p) q (by omega) (homogeneousAction M i p (i + p) rfl a m) =
      (n * i).negOnePow • homogeneousAction N i (p + n) q (by omega) a
        (s.val.v p (p + n) rfl m) := by
  have he := congrArg (fun g : A.X.X i ⊗ M.X.X p ⟶ N.X.X q => g (a ⊗ₜ[R] m))
    ((isALinear_iff_components s.val).1 s.property i p q h)
  simpa only [homogeneousAction, TensorProduct.curry_apply, ModuleCat.comp_apply,
    Units.smul_def, ModuleCat.hom_smul, LinearMap.smul_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] using he

end DGAlgebra
