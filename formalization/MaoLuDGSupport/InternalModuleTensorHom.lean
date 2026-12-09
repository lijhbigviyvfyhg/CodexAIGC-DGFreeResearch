import MaoLuDGSupport.InternalModuleTensorHomAction

universe u v
open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {B A : Mon_ C} (M : Bimod B A) [Closed M.X]

def tensorHomModuleStructure (K : C) : Mod_Class A.X ((ihom M.X).obj K) where
  smul := tensorHomAction M K
  one_smul' := tensorHomAction_unit M K
  mul_smul' := tensorHomAction_assoc M K

def tensorHomModule (K : C) : Mod_ C A.X where
  X := (ihom M.X).obj K
  mod := tensorHomModuleStructure M K

theorem tensorHomAction_naturality {K L : C} (f : K ⟶ L) :
    tensorHomAction M K ≫ (ihom M.X).map f =
      A.X ◁ (ihom M.X).map f ≫ tensorHomAction M L := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_natural_left]
  simp only [uncurry_eq]
  rw [tensorHomAction_ev, tensorHomAction_ev]
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, ihom.ev_naturality]

def tensorHomModuleFunctor : C ⥤ Mod_ C A.X where
  obj := tensorHomModule M
  map f := Mod_.Hom.mk' ((ihom M.X).map f) (tensorHomAction_naturality M f)
  map_id K := by
    apply Mod_.hom_ext
    exact (ihom M.X).map_id K
  map_comp f g := by
    apply Mod_.hom_ext
    exact (ihom M.X).map_comp f g

theorem tensorHom_uncurry_action {K N : C} (f : N ⟶ (ihom M.X).obj K) :
    uncurry (A.X ◁ f ≫ tensorHomAction M K) =
      (α_ M.X A.X N).inv ≫ M.actRight ▷ N ≫ uncurry f := by
  rw [uncurry_natural_left, uncurry_eq, tensorHomAction_ev]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  rfl

theorem tensorHomLinear_iff_balanced (N : Mod_ C A.X) {K : C} (f : N.X ⟶ (ihom M.X).obj K) :
    γ[A.X,N.X] ≫ f = A.X ◁ f ≫ tensorHomAction M K ↔
      M.actRight ▷ N.X ≫ uncurry f =
        (α_ M.X A.X N.X).hom ≫ M.X ◁ γ[A.X,N.X] ≫ uncurry f := by
  constructor
  · intro h
    have hh := congrArg (fun g => uncurry g) h
    dsimp only at hh
    rw [uncurry_natural_left, tensorHom_uncurry_action] at hh
    apply (cancel_epi (α_ M.X A.X N.X).inv).1
    simpa only [Iso.inv_hom_id_assoc] using hh.symm
  · intro h
    apply uncurry_injective
    rw [uncurry_natural_left, tensorHom_uncurry_action, h, Iso.inv_hom_id_assoc]

end DGAlgebra.InternalModule

