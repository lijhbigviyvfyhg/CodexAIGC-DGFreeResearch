import MaoLuA1Diagonal
import Mathlib.Algebra.Category.ModuleCat.Products

namespace MaoLuCompact
open CategoryTheory Limits
noncomputable section
universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

/-- The usual compactness condition: every morphism to an arbitrary coproduct
is a finite sum of morphisms to its summands. This quantifies over all objects
and all coproduct families, not over a chosen resolution or test degrees. -/
def IsCompact (X : C) : Prop :=
  ∀ (S : Type w) (Y : S → C) (f : X ⟶ ∐ Y),
    ∃ t : Finset S, ∃ g : ∀ s, X ⟶ Y s, f=∑ s ∈ t, g s ≫ Sigma.ι Y s

theorem isCompact_of_iso {X Y : C} (e : X ≅ Y) (hX : IsCompact.{u,v,w} X) : IsCompact.{u,v,w} Y := by
  intro S V f
  obtain ⟨t,g,hg⟩ := hX S V (e.hom ≫ f)
  refine ⟨t,fun s => e.inv ≫ g s,?_⟩
  calc
    f=e.inv ≫ (e.hom ≫ f) := by simp
    _=e.inv ≫ ∑ s ∈ t, g s ≫ Sigma.ι V s := by rw [hg]
    _=∑ s ∈ t, (e.inv ≫ g s) ≫ Sigma.ι V s := by
      simp only [Preadditive.comp_sum,Category.assoc]

theorem isCompact_of_retract {X Y : C} (j : X ⟶ Y) (r : Y ⟶ X) (hjr : j ≫ r=𝟙 X)
    (hY : IsCompact.{u,v,w} Y) : IsCompact.{u,v,w} X := by
  intro S V f
  obtain ⟨t,g,hg⟩ := hY S V (r ≫ f)
  refine ⟨t,fun s => j ≫ g s,?_⟩
  calc
    f=j ≫ (r ≫ f) := by rw [← Category.assoc,hjr,Category.id_comp]
    _=j ≫ ∑ s ∈ t, g s ≫ Sigma.ι V s := by rw [hg]
    _=∑ s ∈ t, (j ≫ g s) ≫ Sigma.ι V s := by
      simp only [Preadditive.comp_sum,Category.assoc]

end
end MaoLuCompact
