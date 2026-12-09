import MaoLuKernelRecovery

namespace MaoLuExplicitLifts
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open MaoLuQuasiIsoPicard MaoLuKoszulEvaluation MaoLuKoszulFunctors MaoLuKoszulGenerators
open CochainComplex.HomComplex
open scoped Mon_Class Mod_Class
noncomputable section
variable {R : Type} [CommRing R] {A B C : DGAlgebra.Algebra R}

theorem restricted_homogeneousAction (f : A ⟶ B) (M : LeftModule B)
    (i p q : ℤ) (h : i+p=q) (a : A.X.X i) (v : M.X.X p) :
    homogeneousAction ((restrictScalars f).obj M) i p q h a v =
      homogeneousAction M i p q h (f.hom.f i a) v := by
  change (actionCochain ((restrictScalars f).obj M) i a).v p q (by omega) v = _
  rw [restrictScalars_actionCochain]
  rfl

theorem graph_right_element (f : A ⟶ B) (p i q : ℤ) (h : p+i=q)
    (b : B.X.X p) (a : A.X.X i) :
    rightElem (graph f) p i q h b a = mulElem B p i q h b (f.hom.f i a) := by
  change μ[B.X].f q ((B.X ◁ f.hom).f q (tmul B.X A.X p i q h b a)) = _
  rw [tmul_whiskerLeft]
  rfl

theorem graph_rightOperator_unit (f : A ⟶ B) (i : ℤ) (a : A.X.X i) :
    ((bimoduleRightActionEndHom (graph f)).hom.f i a).val.v 0 i (zero_add i) (unitElem B) =
      f.hom.f i a := by
  rw [bimoduleRightActionEndHom_v]
  change (i*0).negOnePow • rightElem (graph f) 0 i i (zero_add i) (unitElem B) a = _
  rw [graph_right_element]
  simp only [mul_zero, Int.negOnePow_zero, one_smul, mulElem_unit_left]

theorem graphHom_homogeneousAction (f : A ⟶ B) (P : Bimod B C)
    (i p q : ℤ) (h : i+p=q) (a : A.X.X i)
    (z : aLinearCochains (regularModule B) (InternalBimodule.toLeftModule P) p) :
    homogeneousAction (InternalBimodule.toLeftModule (fullHomObject (graph f) P)) i p q h a z =
      (i*p).negOnePow • moduleCochainComp
        ((bimoduleRightActionEndHom (graph f)).hom.f i a) z h := by
  change homogeneousAction
    ((restrictScalars (bimoduleRightActionEndHom (graph f))).obj
      ((moduleEndHomFunctor (InternalBimodule.toLeftModule (graph f))).obj
        (InternalBimodule.toLeftModule P))) i p q h a z = _
  rw [restricted_homogeneousAction, moduleEndHom_homogeneousAction]

theorem graphHomEvaluate_action (f : A ⟶ B) (P : Bimod B C)
    (i p q : ℤ) (h : i+p=q) (a : A.X.X i)
    (z : aLinearCochains (regularModule B) (InternalBimodule.toLeftModule P) p) :
    regularHomEvaluate (InternalBimodule.toLeftModule P) q
      (homogeneousAction (InternalBimodule.toLeftModule (fullHomObject (graph f) P)) i p q h a z) =
    homogeneousAction ((restrictScalars f).obj (InternalBimodule.toLeftModule P)) i p q h a
      (regularHomEvaluate (InternalBimodule.toLeftModule P) p z) := by
  rw [graphHom_homogeneousAction, restricted_homogeneousAction]
  change (((i*p).negOnePow •
    (((bimoduleRightActionEndHom (graph f)).hom.f i a).val.comp z.val h)).v
      0 q (zero_add q) (unitElem B)) = _
  rw [Cochain.units_smul_v, Cochain.comp_v _ _ h 0 i q (zero_add i) h]
  change (i*p).negOnePow • z.val.v i q h
    (((bimoduleRightActionEndHom (graph f)).hom.f i a).val.v 0 i (zero_add i) (unitElem B)) = _
  rw [graph_rightOperator_unit, regularHom_homogeneous_value]
  rw [smul_smul, mul_comm p i, Int.units_mul_self, one_smul]

def graphHomEvaluationModuleMap (f : A ⟶ B) (P : Bimod B C) :
    InternalBimodule.toLeftModule (fullHomObject (graph f) P) ⟶
      (restrictScalars f).obj (InternalBimodule.toLeftModule P) :=
  Mod_.Hom.mk' (regularHomEvaluationChain (InternalBimodule.toLeftModule P)) (by
    exact ((isModHom_iff_actionComponent
      (M := InternalBimodule.toLeftModule (fullHomObject (graph f) P))
      (N := (restrictScalars f).obj (InternalBimodule.toLeftModule P)) _).2 (by
      intro i p q h
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro a z
      exact graphHomEvaluate_action f P i p q h a z)).smul_hom)

end
end MaoLuExplicitLifts
