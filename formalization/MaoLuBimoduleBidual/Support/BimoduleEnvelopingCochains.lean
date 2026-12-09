import MaoLuBimoduleBidual.Support.TensorModuleCochainLinearity
import MaoLuBimoduleBidual.Support.BimoduleEndActionCochains

/-! Actual enveloping-algebra linearity of homogeneous bimodule maps, including both actions. -/

universe u
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A C : Algebra R}

theorem bimoduleEnveloping_restrictLeft_action (P : Bimod A C) :
    actionMap (InternalModule.tensorRestrictLeft A (InternalBimodule.braidedOpposite C)
      (InternalBimodule.envelopingModule P)) = P.actLeft := by
  change (InternalModule.tensorMonoidLeft A (InternalBimodule.braidedOpposite C)).hom ▷ P.X ≫
    InternalModule.tensorJoinAction P.actLeft
      (actionMap (InternalBimodule.toOppositeLeftModule P)) = P.actLeft
  exact InternalModule.tensorJoinAction_restrictLeft A (InternalBimodule.braidedOpposite C)
    P.actLeft (actionMap (InternalBimodule.toOppositeLeftModule P))
      (InternalModule.toBimodObj (InternalBimodule.braidedOpposite C)
        (InternalBimodule.toOppositeLeftModule P)).one_actLeft

theorem bimoduleEnveloping_restrictRight_action (P : Bimod A C) :
    actionMap (InternalModule.tensorRestrictRight A (InternalBimodule.braidedOpposite C)
      (InternalBimodule.envelopingModule P)) = actionMap (InternalBimodule.toOppositeLeftModule P) := by
  change (InternalModule.tensorMonoidRight A (InternalBimodule.braidedOpposite C)).hom ▷ P.X ≫
    InternalModule.tensorJoinAction P.actLeft (actionMap (InternalBimodule.toOppositeLeftModule P)) =
      actionMap (InternalBimodule.toOppositeLeftModule P)
  exact InternalModule.tensorJoinAction_restrictRight A (InternalBimodule.braidedOpposite C)
    P.actLeft (actionMap (InternalBimodule.toOppositeLeftModule P)) P.one_actLeft

theorem isALinear_bimoduleEnveloping_iff (P Q : Bimod A C) {n : ℤ} (f : CochainComplex.HomComplex.Cochain P.X Q.X n) :
    IsALinear (M := InternalBimodule.envelopingModule P) (N := InternalBimodule.envelopingModule Q) f ↔
      IsALinear (M := InternalBimodule.toLeftModule P) (N := InternalBimodule.toLeftModule Q) f ∧
      IsALinear (M := InternalBimodule.toOppositeLeftModule P)
        (N := InternalBimodule.toOppositeLeftModule Q) f := by
  have hl : IsALinear (M := InternalModule.tensorRestrictLeft A (InternalBimodule.braidedOpposite C)
        (InternalBimodule.envelopingModule P))
      (N := InternalModule.tensorRestrictLeft A (InternalBimodule.braidedOpposite C)
        (InternalBimodule.envelopingModule Q)) f ↔
        IsALinear (M := InternalBimodule.toLeftModule P) (N := InternalBimodule.toLeftModule Q) f := by
    rw [isALinear_iff_action_equation, isALinear_iff_action_equation,
      bimoduleEnveloping_restrictLeft_action P, bimoduleEnveloping_restrictLeft_action Q]
    rfl
  have hr : IsALinear (M := InternalModule.tensorRestrictRight A (InternalBimodule.braidedOpposite C)
        (InternalBimodule.envelopingModule P))
      (N := InternalModule.tensorRestrictRight A (InternalBimodule.braidedOpposite C)
        (InternalBimodule.envelopingModule Q)) f ↔
        IsALinear (M := InternalBimodule.toOppositeLeftModule P)
          (N := InternalBimodule.toOppositeLeftModule Q) f := by
    rw [isALinear_iff_action_equation, isALinear_iff_action_equation,
      bimoduleEnveloping_restrictRight_action P, bimoduleEnveloping_restrictRight_action Q]
  exact (isALinear_tensor_iff_restrictions (A := A) (B := InternalBimodule.braidedOpposite C)
    (M := InternalBimodule.envelopingModule P) (N := InternalBimodule.envelopingModule Q) f).trans (and_congr hl hr)

def bimoduleLeftCochainLinearMap (P Q : Bimod A C) (n : ℤ) :
    aLinearCochains (InternalBimodule.envelopingModule P) (InternalBimodule.envelopingModule Q) n →ₗ[R]
      aLinearCochains (InternalBimodule.toLeftModule P) (InternalBimodule.toLeftModule Q) n where
  toFun f := ⟨f.val, ((isALinear_bimoduleEnveloping_iff P Q f.val).1 f.property).1⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem bimoduleLeftCochainLinearMap_isEndActionLinear (P Q : Bimod A C) {n : ℤ}
    (f : aLinearCochains (InternalBimodule.envelopingModule P) (InternalBimodule.envelopingModule Q) n) :
    IsEndActionLinear (bimoduleRightActionEndHom P) (bimoduleRightActionEndHom Q)
      (bimoduleLeftCochainLinearMap P Q n f) :=
  (isEndActionLinear_iff_isALinear_opposite _).2
    (((isALinear_bimoduleEnveloping_iff P Q f.val).1 f.property).2)

end DGAlgebra
