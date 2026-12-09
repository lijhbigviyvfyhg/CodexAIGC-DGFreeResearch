import MaoLuDGSupport.ComplexTensorHomAdjunction
import DGAlgebra.ModuleTensorHom
import MaoLuScalarSupport.ModuleHomUnderlying

universe u
open CategoryTheory MonoidalCategory HomologicalComplex BraidedCategory
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def complexLeftCurry {M T N : Complex.{u,u} R} (f : M ⊗ T ⟶ N) : T ⟶ linearHomComplex M N :=
  complexCurry ((β_ T M).hom ≫ f)

theorem complexBraiding_apply (K L : Complex.{u,u} R) (i j q : ℤ) (h : i + j = q)
    (a : K.X i) (b : L.X j) :
    (β_ K L).hom.f q (ιTensorObj K L i j q h (a ⊗ₜ[R] b)) =
      (i * j).negOnePow • ιTensorObj L K j i q (by omega) (b ⊗ₜ[R] a) := by
  have he := congrArg (fun g : K.X i ⊗ L.X j ⟶ (L ⊗ K).X q => g (a ⊗ₜ[R] b))
    (ι_complexKoszulBraidingHom K L i j q h)
  simpa only [ModuleCat.comp_apply, Units.smul_def, ModuleCat.hom_smul,
    LinearMap.smul_apply, ModuleCat.MonoidalCategory.braiding_hom_apply] using he

theorem complexLeftCurry_v {M T N : Complex.{u,u} R} (f : M ⊗ T ⟶ N)
    (j : ℤ) (t : T.X j) (i q : ℤ) (h : i + j = q) (m : M.X i) :
    ((complexLeftCurry f).f j t).v i q h m =
      (j * i).negOnePow • f.f q (ιTensorObj M T i j q h (m ⊗ₜ[R] t)) := by
  change f.f q ((β_ T M).hom.f q (ιTensorObj T M j i q (by omega) (t ⊗ₜ[R] m))) = _
  rw [complexBraiding_apply]
  simp only [Units.smul_def, map_zsmul]

variable {A : Algebra R} {M N : LeftModule A} {T : Complex.{u,u} R}

theorem rightTensorHom_action_apply (f : InternalModule.rightTensor M T ⟶ N)
    (i p j : ℤ) (a : A.X.X i) (m : M.X.X p) (t : T.X j) :
    f.hom.f (i + p + j) (ιTensorObj M.X T (i + p) j (i + p + j) rfl
        (homogeneousAction M i p (i + p) rfl a m ⊗ₜ[R] t)) =
      homogeneousAction N i (p + j) (i + p + j) (by omega) a
        (f.hom.f (p + j) (ιTensorObj M.X T p j (p + j) rfl (m ⊗ₜ[R] t))) := by
  have hf := (isModHom_iff_actionComponent f.hom).1 (Mod_.Hom.isMod_Hom f)
    i (p + j) (i + p + j) (by omega)
  have he := congrArg (fun g => (A.X.X i ◁ ιTensorObj M.X T p j (p + j) rfl) ≫ g) hf
  dsimp only at he
  rw [← Category.assoc, rightTensor_actionComponent, Category.assoc] at he
  have hv := congrArg (fun g : A.X.X i ⊗ (M.X.X p ⊗ T.X j) ⟶ N.X.X (i + p + j) =>
    g (a ⊗ₜ[R] (m ⊗ₜ[R] t))) he
  simpa only [homogeneousAction, TensorProduct.curry_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.associator_inv_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] using hv

theorem rightTensorHom_action_apply' (f : InternalModule.rightTensor M T ⟶ N)
    (i p j q : ℤ) (h : i + p + j = q) (a : A.X.X i) (m : M.X.X p) (t : T.X j) :
    f.hom.f q (ιTensorObj M.X T (i + p) j q h
        (homogeneousAction M i p (i + p) rfl a m ⊗ₜ[R] t)) =
      homogeneousAction N i (p + j) q (by omega) a
        (f.hom.f (p + j) (ιTensorObj M.X T p j (p + j) rfl (m ⊗ₜ[R] t))) := by
  subst q
  exact rightTensorHom_action_apply f i p j a m t

theorem isALinear_complexLeftCurry (f : InternalModule.rightTensor M T ⟶ N)
    (j : ℤ) (t : T.X j) : IsALinear ((complexLeftCurry f.hom).f j t) := by
  intro i k hik a
  subst k
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.comp_v _ _ rfl p (i + p) q (by omega) (by omega),
    Cochain.units_smul_v,
    Cochain.comp_v _ _ (by omega) p (p + j) q rfl (by omega)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change ((complexLeftCurry f.hom).f j t).v (i + p) q (by omega)
      (homogeneousAction M i p (i + p) rfl a m) =
    (j * i).negOnePow • homogeneousAction N i (p + j) q (by omega) a
      (((complexLeftCurry f.hom).f j t).v p (p + j) rfl m)
  rw [complexLeftCurry_v, complexLeftCurry_v]
  erw [rightTensorHom_action_apply' f i p j q (by omega) a m t]
  rw [mul_add, Int.negOnePow_add]
  simp only [Units.smul_def, Units.val_mul, map_zsmul, smul_smul]
  rfl

end DGAlgebra
