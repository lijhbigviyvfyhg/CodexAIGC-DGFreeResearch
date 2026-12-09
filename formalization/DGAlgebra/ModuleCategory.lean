import DGAlgebra.Modules
import DGAlgebra.Monoidal
import Mathlib.Algebra.Group.TransferInstance

/-! The additive category of strict modules over a genuine DG algebra. -/

universe u

open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

/-- The additive subgroup of chain maps respecting the DG algebra action. -/
def strictModuleHom (M N : LeftModule A) : AddSubgroup (M.X ⟶ N.X) where
  carrier := IsMod_Hom A.X
  zero_mem' := ⟨by
    change γ[A.X,M.X] ≫ 0 = (A.X ◁ (0 : M.X ⟶ N.X)) ≫ γ[A.X,N.X]
    simp⟩
  add_mem' := by
    intro f g hf hg
    constructor
    change γ[A.X,M.X] ≫ (f + g) = (A.X ◁ (f + g)) ≫ γ[A.X,N.X]
    simp only [Preadditive.comp_add, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, hf.smul_hom, hg.smul_hom]
    rfl
  neg_mem' := by
    intro f hf
    constructor
    change γ[A.X,M.X] ≫ (-f) = (tensorLeft A.X).map (-f) ≫ γ[A.X,N.X]
    simp only [Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp, hf.smul_hom]
    rfl

/-- Strict DG module morphisms are exactly the action-respecting chain maps. -/
def strictModuleHomEquiv (M N : LeftModule A) : (M ⟶ N) ≃ strictModuleHom M N where
  toFun f := ⟨f.hom, show IsMod_Hom A.X f.hom from inferInstance⟩
  invFun f := by
    letI : IsMod_Hom A.X f.val := f.property
    exact ⟨f.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance leftModulePreadditive : Preadditive (LeftModule A) where
  homGroup M N := (strictModuleHomEquiv M N).addCommGroup
  add_comp := by
    intro M N P f g h
    apply Mod_.hom_ext
    change (f.hom + g.hom) ≫ h.hom = f.hom ≫ h.hom + g.hom ≫ h.hom
    simp
  comp_add := by
    intro M N P f g h
    apply Mod_.hom_ext
    change f.hom ≫ (g.hom + h.hom) = f.hom ≫ g.hom + f.hom ≫ h.hom
    simp

@[simp] theorem leftModule_zero_hom (M N : LeftModule A) :
    (0 : M ⟶ N).hom = 0 := rfl

@[simp] theorem leftModule_add_hom {M N : LeftModule A} (f g : M ⟶ N) :
    (f + g).hom = f.hom + g.hom := rfl

@[simp] theorem leftModule_neg_hom {M N : LeftModule A} (f : M ⟶ N) :
    (-f).hom = -f.hom := rfl

@[simp] theorem leftModule_sub_hom {M N : LeftModule A} (f g : M ⟶ N) :
    (f - g).hom = f.hom - g.hom := rfl

instance forgetModule_additive : (forgetModule A).Additive where
  map_add := by intros; rfl

instance forgetModule_faithful : (forgetModule A).Faithful where
  map_injective := by intro M N f g h; exact Mod_.hom_ext f g h

end DGAlgebra
