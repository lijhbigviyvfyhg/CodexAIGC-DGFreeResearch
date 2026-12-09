import MaoLuKoszulEvaluation.Support.BimoduleHomDGFunctor
import MaoLuTensorAction.Support.BimoduleTensorHomAdjunction
import MaoLuTensorAction.Support.ModuleHomEvaluationComponents
import MaoLuBimoduleBidual.Support.ModuleEndActionNaturality

/-! Component formulas retain the outer right action in the actual tensor-Hom transpose. -/

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B A C : Algebra R}

theorem bimoduleRightActionEndHom_v (N : Bimod B C) (i : ℤ) (c : C.X.X i)
    (p q : ℤ) (h : p + i = q) (n : N.X.X p) :
    ((bimoduleRightActionEndHom N).hom.f i c).val.v p q h n =
      (i * p).negOnePow • N.actRight.f q
        (ιTensorObj N.X C.X p i q h (n ⊗ₜ[R] c)) :=
  complexLeftCurry_v N.actRight i c p q h n

theorem bimoduleHomRightActionEndHom_v (P : Bimod B A) (N : Bimod B C)
    (i : ℤ) (c : C.X.X i) (p q : ℤ) (h : p + i = q)
    (z : aLinearCochains (InternalBimodule.toLeftModule P) (InternalBimodule.toLeftModule N) p) :
    ((bimoduleRightActionEndHom ((bimoduleHomDGFunctor P).bimoduleObj N)).hom.f i c).val.v p q h z =
      moduleCochainComp z ((bimoduleRightActionEndHom N).hom.f i c) h := by
  have hκ : (bimoduleRightActionEndHom ((bimoduleHomDGFunctor P).bimoduleObj N)).hom =
      (bimoduleRightActionEndHom N ≫
        (bimoduleHomDGFunctor P).endAlgebraMap (InternalBimodule.toLeftModule N)).hom :=
    (bimoduleHomDGFunctor P).bimoduleObj_rightActionCurry N
  rw [hκ]
  rfl

theorem bimoduleTensorHomEquiv_apply_v (P : Bimod B A) (N : LeftModule A) (M : LeftModule B)
    (f : (bimoduleTensorModuleFunctor P).obj N ⟶ M)
    (j : ℤ) (n : N.X.X j) (i q : ℤ) (h : i + j = q) (p : P.X.X i) :
    (((bimoduleTensorHomEquiv P N M) f).hom.f j n).val.v i q h p =
      (j * i).negOnePow • (bimoduleTensorπ P N ≫ f.hom).f q
        (ιTensorObj P.X N.X i j q h (p ⊗ₜ[R] n)) :=
  moduleTensorCurry_apply (bimoduleTensorProjection P N ≫ f) j n i q h p

end DGAlgebra
