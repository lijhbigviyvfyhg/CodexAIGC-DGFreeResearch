import MaoLuScalarSupport.ModuleTensorCurry

universe u
open CategoryTheory MonoidalCategory HomologicalComplex BraidedCategory
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A} {T : Complex.{u,u} R}

theorem isALinear_complexLeftUncurry (g : T ⟶ moduleHomComplex M N) :
    IsALinear (M := InternalModule.rightTensor M T) (N := N)
      (Cochain.ofHom (complexLeftUncurry (g ≫ moduleHomComplexInclusion M N))) := by
  intro i k hik a
  subst k
  simp only [zero_mul, Int.negOnePow_zero, one_smul]
  apply Cochain.ext
  intro p q hpq
  rw [rightTensor_actionCochain,
    Cochain.comp_v _ _ rfl p q q (by omega) (by omega),
    Cochain.comp_v _ _ (by omega) p p q (by omega) (by omega),
    Cochain.ofHom_v, Cochain.ofHom_v]
  apply mapBifunctor.hom_ext (K₁ := M.X) (K₂ := T)
    (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
  intro b j hb
  change b + j = p at hb
  subst p
  rw [← Category.assoc]
  erw [ι_tensorRightCochain_v (actionCochain M i a) T b j (b + j) q (i + b) rfl (by omega) (by omega)]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m t
  change (complexLeftUncurry (g ≫ moduleHomComplexInclusion M N)).f q
      (ιTensorObj M.X T (i + b) j q (by omega)
        (homogeneousAction M i b (i + b) rfl a m ⊗ₜ[R] t)) =
    homogeneousAction N i (b + j) q (by omega) a
      ((complexLeftUncurry (g ≫ moduleHomComplexInclusion M N)).f (b + j)
        (ιTensorObj M.X T b j (b + j) rfl (m ⊗ₜ[R] t)))
  rw [complexLeftUncurry_apply, complexLeftUncurry_apply]
  change ((i + b) * j).negOnePow •
      (g.f j t).val.v (i + b) q (by omega) (homogeneousAction M i b (i + b) rfl a m) =
    homogeneousAction N i (b + j) q (by omega) a
      ((b * j).negOnePow • (g.f j t).val.v b (b + j) rfl m)
  erw [aLinearCochain_action_apply (g.f j t) i b q (by omega) a m]
  have hs : ((i + b) * j).negOnePow * (j * i).negOnePow = (b * j).negOnePow := by
    rw [add_mul, Int.negOnePow_add, mul_comm j i]
    rw [mul_assoc, mul_comm (b * j).negOnePow (i * j).negOnePow, ← mul_assoc,
      Int.units_mul_self, one_mul]
  simp only [Units.smul_def, map_zsmul, smul_smul]
  rw [← Units.val_mul, hs]

def moduleTensorUncurry (g : T ⟶ moduleHomComplex M N) : InternalModule.rightTensor M T ⟶ N :=
  Mod_.Hom.mk' (complexLeftUncurry (g ≫ moduleHomComplexInclusion M N))
    ((isALinear_ofHom_iff _).1 (isALinear_complexLeftUncurry g)).smul_hom

theorem moduleTensorCurry_uncurry (g : T ⟶ moduleHomComplex M N) :
    moduleTensorCurry (moduleTensorUncurry g) = g := by
  apply HomologicalComplex.Hom.ext
  funext j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  apply Subtype.ext
  have h := congrArg (fun f : T ⟶ linearHomComplex M.X N.X => f.f j t)
    (complexLeftCurry_uncurry (g ≫ moduleHomComplexInclusion M N))
  exact h

theorem moduleTensorUncurry_curry (f : InternalModule.rightTensor M T ⟶ N) :
    moduleTensorUncurry (moduleTensorCurry f) = f := by
  apply Mod_.hom_ext
  change complexLeftUncurry (moduleTensorCurry f ≫ moduleHomComplexInclusion M N) = f.hom
  rw [moduleTensorCurry_inclusion, complexLeftUncurry_curry]

end DGAlgebra
