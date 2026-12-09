import MaoLuShiftTwists.ShiftProducts

namespace MaoLuShiftTwists
open CategoryTheory MonoidalCategory DGAlgebra MaoLuTwistFaithful
noncomputable section
universe u v
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {A B C : Mon_ V}

theorem leftElement_restrictLeft (f : A ⟶ B) (M : Bimod B C) (a : 𝟙_ V ⟶ A.X) :
    (leftElementAction _ _ a).app (InternalBimodule.restrictLeftObj f M) =
      (leftElementAction _ _ (a ≫ f.hom)).app M := by
  change (λ_ M.X).inv ≫ a ▷ M.X ≫ (f.hom ▷ M.X ≫ M.actLeft) =
    (λ_ M.X).inv ≫ (a ≫ f.hom) ▷ M.X ≫ M.actLeft
  simp only [comp_whiskerRight,Category.assoc]

theorem rightElement_restrictRight (f : A ⟶ B) (M : Bimod C B) (a : 𝟙_ V ⟶ A.X) :
    (rightElementAction _ _ a).app (InternalBimodule.restrictRightObj f M) =
      (rightElementAction _ _ (a ≫ f.hom)).app M := by
  change (ρ_ M.X).inv ≫ M.X ◁ a ≫ (M.X ◁ f.hom ≫ M.actRight) =
    (ρ_ M.X).inv ≫ M.X ◁ (a ≫ f.hom) ≫ M.actRight
  simp only [whiskerLeft_comp,Category.assoc]

theorem leftElement_restrictRight (f : A ⟶ B) (M : Bimod C B) (c : 𝟙_ V ⟶ C.X) :
    (leftElementAction _ _ c).app (InternalBimodule.restrictRightObj f M) =
      (leftElementAction _ _ c).app M := rfl

theorem rightElement_restrictLeft (f : A ⟶ B) (M : Bimod B C) (c : 𝟙_ V ⟶ C.X) :
    (rightElementAction _ _ c).app (InternalBimodule.restrictLeftObj f M) =
      (rightElementAction _ _ c).app M := rfl

end
end MaoLuShiftTwists
