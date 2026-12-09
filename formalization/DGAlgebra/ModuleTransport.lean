import DGAlgebra.ModuleTensor

/-! Transporting an internal module structure along an isomorphism. -/

universe u v

open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class

noncomputable section

namespace DGAlgebra.InternalModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [Mon_Class A]

def transport (M : Mod_ C A) {Y : C} (e : M.X ≅ Y) : Mod_ C A where
  X := Y
  mod := {
    smul := A ◁ e.inv ≫ γ[A,M.X] ≫ e.hom
    one_smul' := by
      have hunit : η ▷ M.X ≫ γ[A,M.X] = (λ_ M.X).hom :=
        Mod_Class.one_smul (M := A) M.X
      change η ▷ Y ≫ (A ◁ e.inv ≫ γ[A,M.X] ≫ e.hom) = (λ_ Y).hom
      rw [← Category.assoc, ← whisker_exchange, Category.assoc,
        reassoc_of% hunit,
        leftUnitor_naturality_assoc, e.inv_hom_id, Category.comp_id]
    mul_smul' := by
      have hmul : μ ▷ M.X ≫ γ[A,M.X] =
          (α_ A A M.X).hom ≫ A ◁ γ[A,M.X] ≫ γ[A,M.X] :=
        Mod_Class.mul_smul (M := A) M.X
      change μ ▷ Y ≫ (A ◁ e.inv ≫ γ[A,M.X] ≫ e.hom) =
        (α_ A A Y).hom ≫ A ◁ (A ◁ e.inv ≫ γ[A,M.X] ≫ e.hom) ≫
          (A ◁ e.inv ≫ γ[A,M.X] ≫ e.hom)
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← whiskerLeft_comp_assoc A e.hom e.inv, e.hom_inv_id,
        whiskerLeft_id, Category.id_comp, ← whisker_exchange_assoc,
        reassoc_of% hmul,
        associator_naturality_right_assoc] }

def transportIso (M : Mod_ C A) {Y : C} (e : M.X ≅ Y) : M ≅ transport M e := by
  letI : Mod_Class A Y := (transport M e).mod
  letI : IsMod_Hom A e.hom := ⟨by
    change γ[A,M.X] ≫ e.hom = A ◁ e.hom ≫ A ◁ e.inv ≫ γ[A,M.X] ≫ e.hom
    rw [← whiskerLeft_comp_assoc, e.hom_inv_id, whiskerLeft_id, Category.id_comp]⟩
  exact isoOfUnderlyingIso e

end DGAlgebra.InternalModule
