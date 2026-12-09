import MaoLuScalarSupport.InternalInductionUnit

universe u v
open CategoryTheory MonoidalCategory Limits
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalInduction
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A B : Mon_ C}

omit [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
theorem lift_balanced (u : A ⟶ B) {M : Mod_ C A.X} {N : Mod_ C B.X}
    (g : M ⟶ (Mod_.comap u.hom).obj N) :
    ((B.X ◁ u.hom ≫ μ[B.X]) ▷ M.X) ≫ (B.X ◁ g.hom ≫ γ[B.X,N.X]) =
      (α_ B.X A.X M.X).hom ≫ B.X ◁ γ[A.X,M.X] ≫ (B.X ◁ g.hom ≫ γ[B.X,N.X]) := by
  have hg : γ[A.X,M.X] ≫ g.hom =
      (A.X ◁ g.hom) ≫ u.hom ▷ N.X ≫ γ[B.X,N.X] :=
    IsMod_Hom.smul_hom (A := A.X) (f := g.hom)
  simp only [comp_whiskerRight, Category.assoc]
  erw [← whisker_exchange_assoc (μ[B.X]) g.hom, Mod_Class.mul_smul (M := B.X) N.X,
    associator_naturality_right_assoc, associator_naturality_middle_assoc]
  rw [← whiskerLeft_comp_assoc B.X γ[A.X,M.X] g.hom, hg]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← whiskerLeft_comp_assoc B.X (u.hom ▷ M.X) (B.X ◁ g.hom),
    ← whisker_exchange u.hom g.hom, whiskerLeft_comp_assoc]
  rfl

def liftUnderlying (u : A ⟶ B) {M : Mod_ C A.X} {N : Mod_ C B.X}
    (g : M ⟶ (Mod_.comap u.hom).obj N) : ((functor u).obj M).X ⟶ N.X :=
  coequalizer.desc (B.X ◁ g.hom ≫ γ[B.X,N.X]) (by
    simpa only [Category.assoc] using lift_balanced u g)

@[reassoc]
theorem tensorπ_liftUnderlying (u : A ⟶ B) {M : Mod_ C A.X} {N : Mod_ C B.X}
    (g : M ⟶ (Mod_.comap u.hom).obj N) :
    tensorπ u M ≫ liftUnderlying u g = B.X ◁ g.hom ≫ γ[B.X,N.X] :=
  coequalizer.π_desc _ _

def lift (u : A ⟶ B) {M : Mod_ C A.X} {N : Mod_ C B.X}
    (g : M ⟶ (Mod_.comap u.hom).obj N) : (functor u).obj M ⟶ N :=
  Mod_.Hom.mk' (liftUnderlying u g) (by
    apply (cancel_epi ((tensorLeft B.X).map (tensorπ u M))).1
    change (B.X ◁ tensorπ u M) ≫ (γ[B.X,((functor u).obj M).X] ≫ liftUnderlying u g) =
      (B.X ◁ tensorπ u M) ≫ ((B.X ◁ liftUnderlying u g) ≫ γ[B.X,N.X])
    rw [← Category.assoc, tensorπ_action]
    simp only [Category.assoc]
    rw [tensorπ_liftUnderlying,
      ← whiskerLeft_comp_assoc B.X (tensorπ u M) (liftUnderlying u g), tensorπ_liftUnderlying]
    have hf : ((α_ B.X B.X M.X).inv ≫ μ[B.X] ▷ M.X) ≫
        (B.X ◁ g.hom ≫ γ[B.X,N.X]) =
          B.X ◁ (B.X ◁ g.hom ≫ γ[B.X,N.X]) ≫ γ[B.X,N.X] :=
      IsMod_Hom.smul_hom (A := B.X) (f := (InternalModule.freeLift B.X g.hom).hom)
    simpa only [Category.assoc] using hf)

@[reassoc]
theorem tensorπ_lift (u : A ⟶ B) {M : Mod_ C A.X} {N : Mod_ C B.X}
    (g : M ⟶ (Mod_.comap u.hom).obj N) :
    tensorπ u M ≫ (lift u g).hom = B.X ◁ g.hom ≫ γ[B.X,N.X] :=
  tensorπ_liftUnderlying u g

end DGAlgebra.InternalInduction
