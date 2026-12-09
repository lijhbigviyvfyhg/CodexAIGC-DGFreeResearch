import MaoLuBimoduleBidual.Support.TensorJoinCochainAction
import MaoLuBimoduleBidual.Support.ModuleCochainActionEquation
import MaoLuScalarSupport.ModuleRestrictionEnriched

/-! Linearity over the actual tensor algebra is equivalent to linearity for its two restricted actions. -/

universe u
open CategoryTheory MonoidalCategory
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}
  {M N : LeftModule (A ⊗ B)}

theorem isALinear_tensor_iff_restrictions {n : ℤ} (f : Cochain M.X N.X n) :
    IsALinear f ↔
      IsALinear (M := InternalModule.tensorRestrictLeft A B M)
        (N := InternalModule.tensorRestrictLeft A B N) f ∧
      IsALinear (M := InternalModule.tensorRestrictRight A B M)
        (N := InternalModule.tensorRestrictRight A B N) f := by
  constructor
  · intro hf
    exact ⟨(restrictScalarsCochainLinearMap (InternalModule.tensorMonoidLeft A B) M N n ⟨f, hf⟩).property,
      (restrictScalarsCochainLinearMap (InternalModule.tensorMonoidRight A B) M N n ⟨f, hf⟩).property⟩
  · rintro ⟨ha, hb⟩
    apply (isALinear_iff_action_equation f).2
    have ha' := (isALinear_iff_action_equation
      (M := InternalModule.tensorRestrictLeft A B M) (N := InternalModule.tensorRestrictLeft A B N) f).1 ha
    have hb' := (isALinear_iff_action_equation
      (M := InternalModule.tensorRestrictRight A B M) (N := InternalModule.tensorRestrictRight A B N) f).1 hb
    have hj := tensorJoinAction_cochain f
      (actionMap (InternalModule.tensorRestrictLeft A B M))
      (actionMap (InternalModule.tensorRestrictLeft A B N))
      (actionMap (InternalModule.tensorRestrictRight A B M))
      (actionMap (InternalModule.tensorRestrictRight A B N)) ha' hb'
    have hM : InternalModule.tensorJoinAction (actionMap (InternalModule.tensorRestrictLeft A B M))
        (actionMap (InternalModule.tensorRestrictRight A B M)) = actionMap M :=
      InternalModule.tensorRestrict_join A B M
    have hN : InternalModule.tensorJoinAction (actionMap (InternalModule.tensorRestrictLeft A B N))
        (actionMap (InternalModule.tensorRestrictRight A B N)) = actionMap N :=
      InternalModule.tensorRestrict_join A B N
    rw [hM, hN] at hj
    exact hj

end DGAlgebra
