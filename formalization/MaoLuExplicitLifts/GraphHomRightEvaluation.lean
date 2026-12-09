import MaoLuExplicitLifts.GraphHomEvaluation
import MaoLuRightActions.ConstantMorphisms

namespace MaoLuExplicitLifts
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open MaoLuQuasiIsoPicard MaoLuKoszulEvaluation MaoLuKoszulFunctors MaoLuConstantModules
open MaoLuKoszulDual MaoLuRightActions CochainComplex.HomComplex
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {A B C : DGAlgebra.Algebra R}

theorem nativeRight_scalar_value (P : Bimod B (constantAlgebra (R := R) S))
    (q : ℤ) (s : S) (v : P.X.X q) :
    ((bimoduleRightActionEndHom P).hom.f 0 (scalarElement s)).val.v q q (add_zero q) v =
      rightElem P q 0 q (add_zero q) v (scalarElement s) := by
  rw [bimoduleRightActionEndHom_v]
  simp only [zero_mul, Int.negOnePow_zero, one_smul]
  rfl

theorem fullHom_right_scalar (T : Bimod B A) (P : Bimod B (constantAlgebra (R := R) S))
    (q : ℤ) (s : S)
    (z : aLinearCochains (InternalBimodule.toLeftModule T) (InternalBimodule.toLeftModule P) q) :
    rightElem (fullHomObject T P) q 0 q (add_zero q) z (scalarElement s) =
      moduleCochainComp z ((bimoduleRightActionEndHom P).hom.f 0 (scalarElement s)) (add_zero q) := by
  calc
    _ = ((bimoduleRightActionEndHom (fullHomObject T P)).hom.f 0
        (scalarElement s)).val.v q q (add_zero q) z := (nativeRight_scalar_value _ q s z).symm
    _ = _ := bimoduleHomRightActionEndHom_v T P 0 (scalarElement s) q q (add_zero q) z

theorem graphHomEvaluate_right (f : A ⟶ B) (P : Bimod B (constantAlgebra (R := R) S))
    (q : ℤ) (s : S) (z : aLinearCochains (regularModule B) (InternalBimodule.toLeftModule P) q) :
    regularHomEvaluate (InternalBimodule.toLeftModule P) q
      (rightElem (fullHomObject (graph f) P) q 0 q (add_zero q) z (scalarElement s)) =
    rightElem P q 0 q (add_zero q)
      (regularHomEvaluate (InternalBimodule.toLeftModule P) q z) (scalarElement s) := by
  rw [fullHom_right_scalar]
  change (z.val.comp ((bimoduleRightActionEndHom P).hom.f 0 (scalarElement s)).val
    (add_zero q)).v 0 q (zero_add q) (unitElem B) = _
  rw [Cochain.comp_v _ _ (add_zero q) 0 q q (zero_add q) (add_zero q)]
  exact nativeRight_scalar_value P q s (regularHomEvaluate (InternalBimodule.toLeftModule P) q z)

def graphHomEvaluationFullMap (f : A ⟶ B) (P : Bimod B (constantAlgebra (R := R) S)) :
    fullHomObject (graph f) P ⟶ InternalBimodule.restrictLeftObj f P where
  hom := regularHomEvaluationChain (InternalBimodule.toLeftModule P)
  left_act_hom := IsMod_Hom.smul_hom (A := A.X) (f := (graphHomEvaluationModuleMap f P).hom)
  right_act_hom := by
    apply constant_right_hom_of_elements
    intro q s z
    change regularHomEvaluate (InternalBimodule.toLeftModule P) q
        (rightElem (fullHomObject (graph f) P) q 0 q (add_zero q) z s) =
      rightElem P q 0 q (add_zero q)
        (regularHomEvaluate (InternalBimodule.toLeftModule P) q z) s
    have hs : s = scalarElement s.val := Subtype.ext rfl
    rw [hs]
    exact graphHomEvaluate_right f P q s.val z

def graphHomRestrictionIso (f : A ⟶ B) (P : Bimod B (constantAlgebra (R := R) S)) :
    fullHomObject (graph f) P ≅ InternalBimodule.restrictLeftObj f P := by
  let g := graphHomEvaluationFullMap f P
  letI : IsIso g.hom := regularHomEvaluationChain_isIso (InternalBimodule.toLeftModule P)
  exact Bimod.isoOfIso (asIso g.hom) g.left_act_hom g.right_act_hom

theorem graphHomRestrictionIso_hom (f : A ⟶ B) (P : Bimod B (constantAlgebra (R := R) S)) :
    (graphHomRestrictionIso f P).hom = graphHomEvaluationFullMap f P := by
  apply Bimod.hom_ext
  rfl

end
end MaoLuExplicitLifts
