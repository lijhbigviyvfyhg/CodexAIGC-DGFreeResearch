import MaoLuTensorAction.Support.BimoduleTensorDGMap
import MaoLuTensorAction.Support.ModuleHomEvaluationComponents
import MaoLuDGSupport.ComplexTensorTripleExt

universe u
set_option maxHeartbeats 150000
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

theorem bimoduleTensorHomTranspose_apply_π (P : Bimod B A) (M N : LeftModule A)
    (i j n p q : ℤ) (hij : i + j = p) (hpq : p + n = q)
    (x : P.X.X i) (m : M.X.X j) (f : aLinearCochains M N n) :
    (bimoduleTensorHomTranspose P M N).hom.f q
        (ιTensorObj ((bimoduleTensorModuleFunctor P).obj M).X (moduleHomComplex M N) p n q hpq
          ((bimoduleTensorπ P M).f p (ιTensorObj P.X M.X i j p hij (x ⊗ₜ[R] m)) ⊗ₜ[R] f)) =
      (bimoduleTensorπ P N).f q (ιTensorObj P.X N.X i (j + n) q (by omega)
        (x ⊗ₜ[R] ((j * n).negOnePow • f.val.v j (j + n) rfl m))) := by
  have h := congrArg (fun k : (P.X ⊗ M.X) ⊗ moduleHomComplex M N ⟶
      ((bimoduleTensorModuleFunctor P).obj N).X =>
        (ιTensorObj P.X M.X i j p hij ▷ (moduleHomComplex M N).X n) ≫
          ιTensorObj (P.X ⊗ M.X) (moduleHomComplex M N) p n q hpq ≫ k.f q)
    (bimoduleTensorHomTranspose_π P M N)
  simp only [HomologicalComplex.comp_f] at h
  rw [ιTensorObj_whiskerRight_f_assoc (bimoduleTensorπ P M) (moduleHomComplex M N) p n q hpq,
    ← comp_whiskerRight_assoc] at h
  rw [ιTensorObj_associator_hom'_assoc P.X M.X (moduleHomComplex M N)
      i j n p (j + n) q hij rfl hpq] at h
  erw [ιTensorObj_whiskerLeft_f_assoc P.X (moduleHomEvaluation M N).hom i (j + n) q (by omega)] at h
  have he := congrArg (fun k : (P.X.X i ⊗ M.X.X j) ⊗ (moduleHomComplex M N).X n ⟶
      ((bimoduleTensorModuleFunctor P).obj N).X.X q => k ((x ⊗ₜ[R] m) ⊗ₜ[R] f)) h
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply] at he
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply] at he
  dsimp only [LinearMap.id_apply] at he
  erw [moduleHomEvaluation_apply M N j n (j + n) rfl m f] at he
  exact he

theorem bimoduleTensorCochainLinearMap_apply_π (P : Bimod B A) (M N : LeftModule A)
    (i j n p q : ℤ) (hij : i + j = p) (hpq : p + n = q)
    (x : P.X.X i) (m : M.X.X j) (f : aLinearCochains M N n) :
    (bimoduleTensorCochainLinearMap P M N n f).val.v p q hpq
        ((bimoduleTensorπ P M).f p (ιTensorObj P.X M.X i j p hij (x ⊗ₜ[R] m))) =
      (n * i).negOnePow • (bimoduleTensorπ P N).f q
        (ιTensorObj P.X N.X i (j + n) q (by omega) (x ⊗ₜ[R] f.val.v j (j + n) rfl m)) := by
  rw [bimoduleTensorCochainLinearMap_v P f p q hpq,
    bimoduleTensorHomTranspose_apply_π P M N i j n p q hij hpq x m f]
  let L : N.X.X (j + n) →ₗ[R] ((bimoduleTensorModuleFunctor P).obj N).X.X q :=
    (((bimoduleTensorπ P N).f q).hom.comp (ιTensorObj P.X N.X i (j + n) q (by omega)).hom).comp
      (TensorProduct.mk R (P.X.X i) (N.X.X (j + n)) x)
  let z := f.val.v j (j + n) rfl m
  have hs : L ((j * n).negOnePow • z) = (j * n).negOnePow • L z :=
    L.toAddMonoidHom.map_zsmul z ((j * n).negOnePow : ℤ)
  change (n * p).negOnePow • L ((j * n).negOnePow • z) = (n * i).negOnePow • L z
  rw [hs, smul_smul]
  congr 1
  rw [← Int.negOnePow_add]
  have h : n * p + j * n = n * i + 2 * (j * n) := by
    rw [← hij]
    ring
  rw [h, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

theorem bimoduleTensorCochainLinearMap_π (P : Bimod B A) {M N : LeftModule A} {n : ℤ}
    (f : aLinearCochains M N n) :
    (Cochain.ofHom (bimoduleTensorπ P M)).comp (bimoduleTensorCochainLinearMap P M N n f).val (zero_add n) =
      (tensorLeftCochain P.X f.val).comp (Cochain.ofHom (bimoduleTensorπ P N)) (add_zero n) := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.ofHom_v]
  apply mapBifunctor.hom_ext (K₁ := P.X) (K₂ := M.X) (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
  intro i j hij
  rw [ι_tensorLeftCochain_v_assoc P.X f.val i j p q (j + n) hij hpq rfl, Linear.units_smul_comp]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x m
  simpa only [ModuleCat.comp_apply, Units.smul_def, ModuleCat.hom_smul, LinearMap.smul_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] using
      bimoduleTensorCochainLinearMap_apply_π P M N i j n p q hij hpq x m f

theorem bimoduleTensorCochainLinearMap_val (P : Bimod B A) {M N : LeftModule A} {n : ℤ}
    (f : aLinearCochains M N n) :
    (bimoduleTensorCochainLinearMap P M N n f).val = relativeTensorLeftCochain (bimoduleRightModule P) f := by
  apply relativeTensorCochain_hom_ext (bimoduleRightModule P) M
  rw [relativeTensorπ_leftCochain (bimoduleRightModule P) f]
  exact bimoduleTensorCochainLinearMap_π P f

end DGAlgebra
