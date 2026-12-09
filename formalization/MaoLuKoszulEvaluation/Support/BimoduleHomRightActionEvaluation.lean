import MaoLuKoszulEvaluation.Support.BimoduleHomRightActionComponents

/-! Evaluating the retained right action on Hom gives its actual Koszul sign. -/

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B A C : Algebra R}

theorem bimoduleHom_actRight_evaluate (P : Bimod B A) (N : Bimod B C)
    (i q : ℤ) (c : C.X.X i)
    (z : aLinearCochains (InternalBimodule.toLeftModule P) (InternalBimodule.toLeftModule N) q)
    (s t : ℤ) (hst : s + (q + i) = t) (p : P.X.X s) :
    (((bimoduleHomDGFunctor P).bimoduleObj N).actRight.f (q + i)
      (ιTensorObj ((bimoduleHomDGFunctor P).bimoduleObj N).X C.X q i (q + i) rfl
        (z ⊗ₜ[R] c))).val.v s t hst p =
      (i * s).negOnePow • N.actRight.f t
        (ιTensorObj N.X C.X (s + q) i t (by omega)
          (z.val.v s (s + q) rfl p ⊗ₜ[R] c)) := by
  let H := (bimoduleHomDGFunctor P).bimoduleObj N
  let v : aLinearCochains (InternalBimodule.toLeftModule P) (InternalBimodule.toLeftModule N) (q + i) :=
    H.actRight.f (q + i) (ιTensorObj H.X C.X q i (q + i) rfl (z ⊗ₜ[R] c))
  have h := bimoduleHomRightActionEndHom_v P N i c q (q + i) rfl z
  rw [bimoduleRightActionEndHom_v] at h
  have hv := congrArg (fun w : aLinearCochains (InternalBimodule.toLeftModule P)
      (InternalBimodule.toLeftModule N) (q + i) => w.val.v s t hst p) h
  change ((i * q).negOnePow • v.val).v s t hst p =
    (z.val.comp ((bimoduleRightActionEndHom N).hom.f i c).val rfl).v s t hst p at hv
  rw [Cochain.units_smul_v, Cochain.comp_v _ _ rfl s (s + q) t rfl (by omega)] at hv
  change (i * q).negOnePow • v.val.v s t hst p =
    ((bimoduleRightActionEndHom N).hom.f i c).val.v (s + q) t (by omega)
      (z.val.v s (s + q) rfl p) at hv
  rw [bimoduleRightActionEndHom_v] at hv
  have hh := congrArg (fun x : N.X.X t => (i * q).negOnePow • x) hv
  dsimp only at hh
  rw [smul_smul, Int.units_mul_self, one_smul, smul_smul, ← Int.negOnePow_add] at hh
  have hs : i * q + i * (s + q) = i * s + 2 * (i * q) := by ring
  rw [hs, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one] at hh
  exact hh

end DGAlgebra
