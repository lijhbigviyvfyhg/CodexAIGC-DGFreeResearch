import MaoLuBimoduleBidual.Support.ModuleEndActionCochains
import MaoLuBimoduleBidual.Support.InternalBimoduleEnvelopingAction

/-! Homogeneous endomorphism intertwiners are exactly linear maps for the braided opposite action. -/

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A C : Algebra R}

theorem bimoduleEndActionCochain_eq_oppositeAction (P : Bimod A C) (i : ℤ) (c : C.X.X i) :
    ((bimoduleRightActionEndHom P).hom.f i c).val =
      actionCochain (InternalBimodule.toOppositeLeftModule P) i c := by
  apply Cochain.ext
  intro p q hpq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change ((complexLeftCurry P.actRight).f i c).v p q hpq m = _
  rw [complexLeftCurry_v]
  change (i * p).negOnePow • P.actRight.f q
      (ιTensorObj P.X C.X p i q hpq (m ⊗ₜ[R] c)) =
    P.actRight.f q ((β_ C.X P.X).hom.f q
      (ιTensorObj C.X P.X i p q (by omega) (c ⊗ₜ[R] m)))
  rw [complexBraiding_apply]
  simp only [Units.smul_def, map_zsmul]

theorem isEndActionLinear_iff_isALinear_opposite {P Q : Bimod A C} {n : ℤ}
    (f : aLinearCochains (InternalBimodule.toLeftModule P) (InternalBimodule.toLeftModule Q) n) :
    IsEndActionLinear (bimoduleRightActionEndHom P) (bimoduleRightActionEndHom Q) f ↔
      IsALinear (M := InternalBimodule.toOppositeLeftModule P)
        (N := InternalBimodule.toOppositeLeftModule Q) f.val := by
  constructor
  · intro hf i t h c
    have hc := congrArg Subtype.val (hf i t h c)
    change ((bimoduleRightActionEndHom P).hom.f i c).val.comp f.val h =
      (n * i).negOnePow • f.val.comp ((bimoduleRightActionEndHom Q).hom.f i c).val (by omega) at hc
    rw [bimoduleEndActionCochain_eq_oppositeAction, bimoduleEndActionCochain_eq_oppositeAction] at hc
    exact hc
  · intro hf i t h c
    apply Subtype.ext
    change ((bimoduleRightActionEndHom P).hom.f i c).val.comp f.val h =
      (n * i).negOnePow • f.val.comp ((bimoduleRightActionEndHom Q).hom.f i c).val (by omega)
    rw [bimoduleEndActionCochain_eq_oppositeAction, bimoduleEndActionCochain_eq_oppositeAction]
    exact hf i t h c

end DGAlgebra
