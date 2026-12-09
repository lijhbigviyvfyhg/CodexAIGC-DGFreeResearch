import MaoLuScalarSupport.InternalBimoduleRestrictionTensor
import DGAlgebra.ModuleFreeAdjunction

universe u v
open CategoryTheory MonoidalCategory Limits
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalInduction
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A B : Mon_ C}

def bimodule (u : A ⟶ B) : Bimod B A :=
  InternalBimodule.restrictRightObj u (Bimod.regular B)

def functor (u : A ⟶ B) : Mod_ C A.X ⥤ Mod_ C B.X :=
  InternalModule.toBimod A ⋙ InternalBimodule.tensorLeft (bimodule u) ⋙ InternalModule.fromBimod B

def tensorπ (u : A ⟶ B) (M : Mod_ C A.X) : B.X ⊗ M.X ⟶ ((functor u).obj M).X :=
  coequalizer.π _ _

instance tensorπ_epi (u : A ⟶ B) (M : Mod_ C A.X) : Epi (tensorπ u M) := by
  unfold tensorπ
  infer_instance

instance tensorLeft_tensorπ_epi (u : A ⟶ B) (M : Mod_ C A.X) (T : C) :
    Epi ((tensorLeft T).map (tensorπ u M)) := by
  unfold tensorπ
  infer_instance

@[reassoc]
theorem tensorπ_map (u : A ⟶ B) {M N : Mod_ C A.X} (f : M ⟶ N) :
    tensorπ u M ≫ ((functor u).map f).hom = (B.X ◁ f.hom) ≫ tensorπ u N :=
  balancedTensorWhiskerLeft_π (bimodule u) ((InternalModule.toBimod A).map f)

@[reassoc]
theorem tensorπ_action (u : A ⟶ B) (M : Mod_ C A.X) :
    (B.X ◁ tensorπ u M) ≫ γ[B.X,((functor u).obj M).X] =
      (α_ B.X B.X M.X).inv ≫ μ[B.X] ▷ M.X ≫ tensorπ u M :=
  Bimod.TensorBimod.whiskerLeft_π_actLeft (bimodule u) (InternalModule.toBimodObj A M)

def regularMap (u : A ⟶ B) :
    Bimod.regular A ⟶ InternalBimodule.restrictLeftObj u (bimodule u) where
  hom := u.hom
  left_act_hom := by
    change μ[A.X] ≫ u.hom = (A.X ◁ u.hom) ≫ (u.hom ▷ B.X ≫ μ[B.X])
    rw [IsMon_Hom.mul_hom, tensorHom_def', Category.assoc]
  right_act_hom := by
    change μ[A.X] ≫ u.hom = (u.hom ▷ A.X) ≫ (B.X ◁ u.hom ≫ μ[B.X])
    rw [IsMon_Hom.mul_hom, tensorHom_def, Category.assoc]

def unit (u : A ⟶ B) (M : Mod_ C A.X) : M ⟶ (Mod_.comap u.hom).obj ((functor u).obj M) :=
  (InternalModule.fromBimod A).map
    ((Bimod.leftUnitorBimod (InternalModule.toBimodObj A M)).inv ≫
      Bimod.whiskerRight (regularMap u) (InternalModule.toBimodObj A M) ≫
        (InternalBimodule.restrictLeftTensorIso u (bimodule u) (InternalModule.toBimodObj A M)).hom)

theorem unit_hom (u : A ⟶ B) (M : Mod_ C A.X) :
    (unit u M).hom = InternalModule.freeUnit B.X M.X ≫ tensorπ u M := by
  dsimp only [unit, InternalModule.fromBimod, Bimod.comp_hom']
  change (Bimod.leftUnitorBimod (InternalModule.toBimodObj A M)).inv.hom ≫
    (Bimod.whiskerRight (regularMap u) (InternalModule.toBimodObj A M)).hom ≫
      (InternalBimodule.restrictLeftTensorIso u (bimodule u) (InternalModule.toBimodObj A M)).hom.hom = _
  rw [InternalBimodule.restrictLeftTensorIso_hom_hom]
  erw [Category.comp_id]
  change ((λ_ M.X).inv ≫ η[A.X] ▷ M.X ≫ coequalizer.π _ _) ≫
    balancedTensorWhiskerRight (regularMap u) (InternalModule.toBimodObj A M) = _
  rw [Category.assoc, Category.assoc, balancedTensorWhiskerRight_π]
  change (λ_ M.X).inv ≫ η[A.X] ▷ M.X ≫ u.hom ▷ M.X ≫ tensorπ u M = _
  rw [← comp_whiskerRight_assoc, IsMon_Hom.one_hom]
  exact (Category.assoc _ _ _).symm

def projection (u : A ⟶ B) (M : Mod_ C A.X) :
    (InternalModule.freeFunctor B.X).obj M.X ⟶ (functor u).obj M :=
  Mod_.Hom.mk' (tensorπ u M) (by
    change ((α_ B.X B.X M.X).inv ≫ μ[B.X] ▷ M.X) ≫ tensorπ u M =
      (B.X ◁ tensorπ u M) ≫ γ[B.X,((functor u).obj M).X]
    simpa only [Category.assoc] using (tensorπ_action u M).symm)

end DGAlgebra.InternalInduction
