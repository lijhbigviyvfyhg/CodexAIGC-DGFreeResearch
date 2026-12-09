import MaoLuExtKernelGraphs
import MaoLuKernelRecovery.Support.BimoduleOppositeTensorBimodule

namespace MaoLuKernelRecovery
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod
open MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem oppositeLeft_action (P : Bimod A B) :
    actionMap (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor A B).obj P)) =
      actionMap (rightAsLeft P) := by
  change ((bimoduleOppositeFunctor A B).obj P).actLeft = rightAsLeftAction P
  rw [bimoduleOppositeFunctor_actLeft]
  rfl

def oppositeLeftIso (P : Bimod A B) :
    InternalBimodule.toLeftModule ((bimoduleOppositeFunctor A B).obj P) ≅ rightAsLeft P := by
  let f : InternalBimodule.toLeftModule ((bimoduleOppositeFunctor A B).obj P) ⟶ rightAsLeft P :=
    Mod_.Hom.mk' (𝟙 P.X) (by
      change actionMap (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor A B).obj P)) ≫ 𝟙 _ =
        B.X ◁ 𝟙 P.X ≫ actionMap (rightAsLeft P)
      rw [oppositeLeft_action, Category.comp_id, whiskerLeft_id, Category.id_comp])
  letI : IsIso f.hom := by change IsIso (𝟙 P.X); infer_instance
  exact InternalModule.isoOfUnderlyingIsIso f

theorem oppositeLeftIso_hom (P : Bimod A B) : (oppositeLeftIso P).hom.hom = 𝟙 P.X := rfl

theorem oppositeLeft_isKInjective (P : Bimod A B) (hP : IsKInjective (rightAsLeft P)) :
    IsKInjective (InternalBimodule.toLeftModule ((bimoduleOppositeFunctor A B).obj P)) :=
  isKInjective_moduleIso (oppositeLeftIso P).symm hP

end
end MaoLuKernelRecovery
