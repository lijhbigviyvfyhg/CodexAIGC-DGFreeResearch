import MaoLuTensorAction.Support.ModuleHomEvaluationComponents
import MaoLuDGSupport.ComplexTensorTripleExt

universe u
set_option maxHeartbeats 150000
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleEnrichedCompositionTranspose_assoc (M N P : LeftModule A) :
    (α_ M.X (moduleHomComplex M N) (moduleHomComplex N P)).hom ≫
        (moduleEnrichedCompositionTranspose M N P).hom =
      ((moduleHomEvaluation M N).hom ▷ moduleHomComplex N P) ≫ (moduleHomEvaluation N P).hom := by
  change (α_ M.X (moduleHomComplex M N) (moduleHomComplex N P)).hom ≫
    ((α_ M.X (moduleHomComplex M N) (moduleHomComplex N P)).inv ≫
      ((moduleHomEvaluation M N).hom ⊗ₘ 𝟙 (moduleHomComplex N P)) ≫
        (moduleHomEvaluation N P).hom) = _
  rw [Iso.hom_inv_id_assoc, tensorHom_id]

theorem moduleEnrichedCompositionTranspose_apply (M N P : LeftModule A)
    (i n m k q : ℤ) (hnm : n + m = k) (hiq : i + k = q)
    (x : M.X.X i) (f : aLinearCochains M N n) (g : aLinearCochains N P m) :
    (moduleEnrichedCompositionTranspose M N P).hom.f q
        (ιTensorObj M.X (moduleHomComplex M N ⊗ moduleHomComplex N P) i k q hiq
          (x ⊗ₜ[R] (ιTensorObj (moduleHomComplex M N) (moduleHomComplex N P) n m k hnm (f ⊗ₜ[R] g)))) =
      ((i + n) * m + i * n).negOnePow •
        g.val.v (i + n) q (by omega) (f.val.v i (i + n) rfl x) := by
  let H := moduleHomComplex M N
  let K := moduleHomComplex N P
  let E : M.X ⊗ H ⟶ N.X := (moduleHomEvaluation M N).hom
  let V : N.X ⊗ K ⟶ P.X := (moduleHomEvaluation N P).hom
  have h₀ : (α_ M.X H K).hom ≫ (moduleEnrichedCompositionTranspose M N P).hom = (E ▷ K) ≫ V :=
    moduleEnrichedCompositionTranspose_assoc M N P
  have h := congrArg (fun t : (M.X ⊗ H) ⊗ K ⟶ P.X =>
      (ιTensorObj M.X H i n (i + n) rfl ▷ K.X m) ≫
        ιTensorObj (M.X ⊗ H) K (i + n) m q (by omega) ≫ t.f q)
    h₀
  simp only [HomologicalComplex.comp_f] at h
  rw [ιTensorObj_associator_hom'_assoc M.X H K i n m (i + n) k q rfl hnm (by omega)] at h
  rw [ιTensorObj_whiskerRight_f_assoc (R := R) (K := M.X ⊗ H) (K' := N.X) E K
    (i + n) m q (by omega)] at h
  have he := congrArg (fun t : (M.X.X i ⊗ H.X n) ⊗ K.X m ⟶ P.X.X q =>
    t ((x ⊗ₜ[R] f) ⊗ₜ[R] g)) h
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply] at he
  erw [ModuleCat.MonoidalCategory.whiskerRight_apply (R := R) (E.f (i + n)) (K.X m)
    (ιTensorObj M.X H i n (i + n) rfl (x ⊗ₜ[R] f)) g] at he
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply (R := R) (M.X.X i)
    (ιTensorObj H K n m k hnm) x (f ⊗ₜ[R] g)] at he
  dsimp only [LinearMap.id_apply] at he
  have hE : E.f (i + n) (ιTensorObj M.X H i n (i + n) rfl (x ⊗ₜ[R] f)) =
      (i * n).negOnePow • f.val.v i (i + n) rfl x :=
    moduleHomEvaluation_apply M N i n (i + n) rfl x f
  have hV (z : N.X.X (i + n)) : V.f q (ιTensorObj N.X K (i + n) m q (by omega) (z ⊗ₜ[R] g)) =
      ((i + n) * m).negOnePow • g.val.v (i + n) q (by omega) z :=
    moduleHomEvaluation_apply N P (i + n) m q (by omega) z g
  rw [hE] at he
  erw [hV ((i * n).negOnePow • f.val.v i (i + n) rfl x)] at he
  have hs : g.val.v (i + n) q (by omega) ((i * n).negOnePow • f.val.v i (i + n) rfl x) =
      (i * n).negOnePow • g.val.v (i + n) q (by omega) (f.val.v i (i + n) rfl x) :=
    (g.val.v (i + n) q (by omega)).hom.toAddMonoidHom.map_zsmul
      (f.val.v i (i + n) rfl x) ((i * n).negOnePow : ℤ)
  rw [hs, smul_smul, ← Int.negOnePow_add] at he
  exact he

theorem moduleEnrichedComposition_apply (M N P : LeftModule A)
    (n m k : ℤ) (hnm : n + m = k) (f : aLinearCochains M N n) (g : aLinearCochains N P m) :
    (moduleEnrichedComposition M N P).f k
        (ιTensorObj (moduleHomComplex M N) (moduleHomComplex N P) n m k hnm (f ⊗ₜ[R] g)) =
      (n * m).negOnePow • moduleCochainComp f g hnm := by
  apply Subtype.ext
  apply Cochain.ext
  intro i q hiq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((moduleTensorCurry (moduleEnrichedCompositionTranspose M N P)).f k
      (ιTensorObj (moduleHomComplex M N) (moduleHomComplex N P) n m k hnm (f ⊗ₜ[R] g))).val.v i q hiq x =
    ((n * m).negOnePow • f.val.comp g.val hnm).v i q hiq x
  rw [moduleTensorCurry_apply, moduleEnrichedCompositionTranspose_apply M N P i n m k q hnm hiq x f g,
    Cochain.units_smul_v, Cochain.comp_v f.val g.val hnm i (i + n) q rfl (by omega)]
  change (k * i).negOnePow • (((i + n) * m + i * n).negOnePow •
      g.val.v (i + n) q (by omega) (f.val.v i (i + n) rfl x)) =
    (n * m).negOnePow • g.val.v (i + n) q (by omega) (f.val.v i (i + n) rfl x)
  rw [smul_smul, ← Int.negOnePow_add]
  congr 1
  have h : k * i + ((i + n) * m + i * n) = n * m + 2 * (i * n + i * m) := by
    rw [← hnm]
    ring
  rw [h, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

end DGAlgebra
