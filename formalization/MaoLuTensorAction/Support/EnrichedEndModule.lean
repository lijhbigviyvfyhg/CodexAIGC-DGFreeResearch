import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Monoidal.Mod_

universe u v w w'
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable (V : Type u) [Category.{v} V] [MonoidalCategory V]
  {C : Type w}

section
variable [EnrichedCategory V C]

def enrichedEndMon (X : C) : Mon_ V where
  X := X ⟶[V] X
  mon := {
    one := eId V X
    mul := eComp V X X X
    one_mul := by
      apply (cancel_epi (λ_ (X ⟶[V] X)).inv).1
      rw [e_id_comp, Iso.inv_hom_id]
    mul_one := by
      apply (cancel_epi (ρ_ (X ⟶[V] X)).inv).1
      rw [e_comp_id, Iso.inv_hom_id]
    mul_assoc := (e_assoc' V X X X X).symm }

def enrichedEndHomModule (X Y : C) : Mod_ V (enrichedEndMon V X).X where
  X := X ⟶[V] Y
  mod := {
    smul := eComp V X X Y
    one_smul' := by
      apply (cancel_epi (λ_ (X ⟶[V] Y)).inv).1
      change (λ_ (X ⟶[V] Y)).inv ≫ eId V X ▷ _ ≫ eComp V X X Y =
        (λ_ (X ⟶[V] Y)).inv ≫ (λ_ (X ⟶[V] Y)).hom
      rw [e_id_comp, Iso.inv_hom_id]
    mul_smul' := (e_assoc' V X X X Y).symm }

end

section
variable [Category.{w'} C] [EnrichedOrdinaryCategory V C]

def enrichedEndHomFunctor (X : C) : C ⥤ Mod_ V (enrichedEndMon V X).X where
  obj := enrichedEndHomModule V X
  map {Y Z} f := Mod_.Hom.mk' (eHomWhiskerLeft V X f) (eComp_eHomWhiskerLeft V X X f)
  map_id Y := by
    apply Mod_.hom_ext
    exact ((eHomFunctor V C).obj (Opposite.op X)).map_id Y
  map_comp f g := by
    apply Mod_.hom_ext
    exact ((eHomFunctor V C).obj (Opposite.op X)).map_comp f g

end

end DGAlgebra
