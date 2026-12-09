import MaoLuExactModels.CofanCompact
import Mathlib.CategoryTheory.Functor.OfSequence

namespace MaoLuExactModels
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]
  (P : ℕ→C) (a : ∀ n, P n⟶P (n+1))

def sequenceCoconeNat {Z : C} (b : ∀ n, P n⟶Z) (hb : ∀ n, a n≫b (n+1)=b n) :
    Functor.ofSequence a ⟶ (Functor.const ℕ).obj Z :=
  NatTrans.ofSequence b (by
    intro n
    rw [Functor.ofSequence_map_homOfLE_succ]
    change a n≫b (n+1)=b n≫𝟙 Z
    exact (hb n).trans (CategoryTheory.Category.comp_id _).symm)

theorem sequenceCocone_map {Z : C} (b : ∀ n, P n⟶Z) (hb : ∀ n, a n≫b (n+1)=b n)
    (i j : ℕ) (hij : i≤j) : (Functor.ofSequence a).map (homOfLE hij)≫b j=b i := by
  have h := (sequenceCoconeNat P a b hb).naturality (homOfLE hij)
  change (Functor.ofSequence a).map (homOfLE hij)≫b j=b i≫𝟙 Z at h
  exact h.trans (CategoryTheory.Category.comp_id _)

theorem finite_sequence_sum_factors_stage {X Z : C} (b : ∀ n, P n⟶Z)
    (hb : ∀ n, a n≫b (n+1)=b n) (t : Finset ℕ) (g : ∀ n, X⟶P n) :
    ∃ n, ∃ h : X⟶P n, (∑ i∈t, g i≫b i)=h≫b n := by
  classical
  let n := t.sup id
  let h : X⟶P n := ∑ i∈t, if hi : i≤n then g i≫(Functor.ofSequence a).map (homOfLE hi) else 0
  refine ⟨n,h,?_⟩
  dsimp only [h]
  rw [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i≤n := Finset.le_sup (f := id) hi
  rw [dif_pos hin,Category.assoc,sequenceCocone_map P a b hb i n hin]

end
end MaoLuExactModels
