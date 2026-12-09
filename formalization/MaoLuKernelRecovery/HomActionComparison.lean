import MaoLuKernelRecovery.ReverseHom

namespace MaoLuKernelRecovery
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulAdjunction MaoLuKoszulEvaluation
open MaoLuKoszulGenerators
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B C : DGAlgebra.Algebra R}

theorem rightActionOperator_eq_accepted (P : Bimod A B) (i : ℤ) (b : B.X.X i) :
    (bimoduleRightActionEndHom P).hom.f i b = rightModuleOperator P i b := by
  change (bimoduleRightActionCurry P).f i b = _
  rw [rightActionCurry_eq_accepted]
  exact rightActionUnit_value P i b

theorem rightAsLeft_actionCochain_v (P : Bimod A B) (i j q : ℤ) (h : j+i=q)
    (b : B.X.X i) (p : P.X.X j) :
    (actionCochain (rightAsLeft P) i b).v j q h p =
      ((bimoduleRightActionEndHom P).hom.f i b).val.v j q h p := by
  change (rightAsLeftAction P).f q (tmul B.X P.X i j q (by omega) b p) = _
  rw [rightAsLeft_tmul, bimoduleRightActionEndHom_v]
  rfl

theorem fullHom_rightAsLeft_action (T : Bimod A C) (P : Bimod A B)
    (i j q : ℤ) (h : j+i=q) (b : B.X.X i)
    (z : aLinearCochains (InternalBimodule.toLeftModule T) (InternalBimodule.toLeftModule P) j) :
    (actionCochain (rightAsLeft (fullHomObject T P)) i b).v j q h z =
      (actionCochain (homOpGradedAction P (InternalBimodule.toLeftModule T)).toModule i b).v j q h z := by
  rw [rightAsLeft_actionCochain_v]
  change ((bimoduleRightActionEndHom ((bimoduleHomDGFunctor T).bimoduleObj P)).hom.f i b).val.v j q h z = _
  rw [bimoduleHomRightActionEndHom_v, homOp_actionCochain_apply,
    rightActionOperator_eq_accepted]

def fullHomRightAsLeftMap (T : Bimod A C) (P : Bimod A B) :
    rightAsLeft (fullHomObject T P) ⟶
      (homOpGradedAction P (InternalBimodule.toLeftModule T)).toModule :=
  Mod_.Hom.mk' (𝟙 _) (by
    exact ((isModHom_iff_actionComponent
      (M := rightAsLeft (fullHomObject T P))
      (N := (homOpGradedAction P (InternalBimodule.toLeftModule T)).toModule) (𝟙 _)).2 (by
      intro i j q h
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro b z
      exact fullHom_rightAsLeft_action T P i j q (by omega) b z)).smul_hom)

def fullHomRightAsLeftIso (T : Bimod A C) (P : Bimod A B) :
    rightAsLeft (fullHomObject T P) ≅
      (homOpGradedAction P (InternalBimodule.toLeftModule T)).toModule := by
  letI : IsIso (fullHomRightAsLeftMap T P).hom := by change IsIso (𝟙 _); infer_instance
  exact InternalModule.isoOfUnderlyingIsIso (fullHomRightAsLeftMap T P)

def firstHomOppositeLeftIso (T : Bimod A C) (P : Bimod A B) :
    InternalBimodule.toLeftModule ((bimoduleOppositeFunctor C B).obj (fullHomObject T P)) ≅
      (homOpGradedAction P (InternalBimodule.toLeftModule T)).toModule :=
  oppositeLeftIso (fullHomObject T P) ≪≫ fullHomRightAsLeftIso T P

theorem firstHomOppositeLeftIso_hom (T : Bimod A C) (P : Bimod A B) :
    (firstHomOppositeLeftIso T P).hom.hom = 𝟙 _ := by
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

end
end MaoLuKernelRecovery
