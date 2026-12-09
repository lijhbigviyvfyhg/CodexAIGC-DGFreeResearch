import MaoLuScalarSupport.InternalInductionLift

universe u v
open CategoryTheory MonoidalCategory Limits
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalInduction
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A B : Mon_ C}

def homEquiv (u : A ⟶ B) (M : Mod_ C A.X) (N : Mod_ C B.X) :
    ((functor u).obj M ⟶ N) ≃ (M ⟶ (Mod_.comap u.hom).obj N) where
  toFun h := unit u M ≫ (Mod_.comap u.hom).map h
  invFun := lift u
  left_inv h := by
    apply Mod_.hom_ext
    apply coequalizer.hom_ext
    change tensorπ u M ≫ (lift u (unit u M ≫ (Mod_.comap u.hom).map h)).hom =
      tensorπ u M ≫ h.hom
    rw [tensorπ_lift]
    have he := congrArg Mod_.Hom.hom
      (InternalModule.freeLift_unlift B.X (projection u M ≫ h))
    change B.X ◁ (InternalModule.freeUnit B.X M.X ≫ (tensorπ u M ≫ h.hom)) ≫ γ[B.X,N.X] =
      tensorπ u M ≫ h.hom at he
    change B.X ◁ ((unit u M).hom ≫ h.hom) ≫ γ[B.X,N.X] = tensorπ u M ≫ h.hom
    rw [unit_hom, Category.assoc]
    exact he
  right_inv g := by
    apply Mod_.hom_ext
    change (unit u M).hom ≫ (lift u g).hom = g.hom
    rw [unit_hom, Category.assoc, tensorπ_lift]
    exact InternalModule.freeUnlift_lift B.X g.hom

def adjunction (u : A ⟶ B) : functor u ⊣ Mod_.comap u.hom :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv u
    homEquiv_naturality_left_symm := by
      intro M' M N f g
      apply Mod_.hom_ext
      apply coequalizer.hom_ext
      change tensorπ u M' ≫ (lift u (f ≫ g)).hom =
        tensorπ u M' ≫ (((functor u).map f).hom ≫ (lift u g).hom)
      rw [tensorπ_lift, ← Category.assoc, tensorπ_map, Category.assoc, tensorπ_lift]
      change B.X ◁ (f.hom ≫ g.hom) ≫ γ[B.X,N.X] =
        (B.X ◁ f.hom) ≫ ((B.X ◁ g.hom) ≫ γ[B.X,N.X])
      rw [whiskerLeft_comp, Category.assoc]
    homEquiv_naturality_right := by
      intro M N N' f g
      change unit u M ≫ (Mod_.comap u.hom).map (f ≫ g) =
        (unit u M ≫ (Mod_.comap u.hom).map f) ≫ (Mod_.comap u.hom).map g
      rw [Functor.map_comp, Category.assoc] }

theorem adjunction_unit_app (u : A ⟶ B) (M : Mod_ C A.X) :
    (adjunction u).unit.app M = unit u M := by
  change unit u M ≫ (Mod_.comap u.hom).map (𝟙 ((functor u).obj M)) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

end DGAlgebra.InternalInduction
