import MaoLuFieldModels.GradedProjections
import MaoLuCompact.Category
import Mathlib.LinearAlgebra.Dimension.Free

namespace MaoLuFieldModels
open CategoryTheory CategoryTheory.Limits Module
noncomputable section

section General
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]

theorem compact_finite_cofan {I : Type} (P : I→C) (c : Cofan P) (hc : IsColimit c)
    {X : C} (hX : MaoLuCompact.IsCompact.{u,v,0} X) (f : X⟶c.pt) :
    ∃ t : Finset I, ∃ g : ∀ i, X⟶P i, f=∑ i∈t, g i≫c.inj i := by
  classical
  let e := hc.coconePointUniqueUpToIso (coproductIsCoproduct P)
  have he (i : I) : c.inj i≫e.hom=Sigma.ι P i :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hc (coproductIsCoproduct P) ⟨i⟩
  obtain ⟨t,g,hg⟩ := hX I P (f≫e.hom)
  refine ⟨t,g,?_⟩
  apply (cancel_mono e.hom).mp
  rw [hg]
  simp only [Preadditive.sum_comp,Category.assoc,he]

end General

variable {k : Type} [Field k]

/-- The entire set of basis vectors in all degrees is finite, using the actual
all-coproduct compactness condition and the actual basis coproduct cofan. -/
theorem compact_graded_basis_finite (V : GradedObject ℤ (ModuleCat.{0} k))
    (hV : MaoLuCompact.IsCompact.{1,0,0} V) : Finite (gradedBasisIndex V) := by
  classical
  obtain ⟨t,g,hg⟩ := compact_finite_cofan (gradedBasisFamily V) (gradedBasisCofan V)
    (gradedBasisCofanIsColimit V) hV (𝟙 V)
  have ht (u : gradedBasisIndex V) : u∈t := by
    by_contra hu
    apply gradedUnit_id_ne_zero (k := k) u.1
    calc
      𝟙 (gradedUnit u.1)=gradedBasisι V u≫(𝟙 V≫gradedBasisπ V u) := by
        rw [Category.id_comp,gradedBasis_pairing_self]
        rfl
      _=gradedBasisι V u≫((∑ s∈t, g s≫gradedBasisι V s)≫gradedBasisπ V u) := by
        change gradedBasisι V u≫(𝟙 V≫gradedBasisπ V u)=_
        rw [hg]
        rfl
      _=0 := by
        simp only [Preadditive.sum_comp,Preadditive.comp_sum,Category.assoc]
        apply Finset.sum_eq_zero
        intro s hs
        have hsu : s≠u := fun h => hu (h ▸ hs)
        rw [gradedBasis_pairing_other V s u hsu,comp_zero,comp_zero]
  exact Finite.of_injective (fun u => (⟨u,ht u⟩ : t)) (fun _ _ h => congrArg Subtype.val h)

theorem finite_graded_component_basis (V : GradedObject ℤ (ModuleCat.{0} k))
    [Finite (gradedBasisIndex V)] (i : ℤ) : Finite (Module.Free.ChooseBasisIndex k (V i)) :=
  Finite.of_injective (fun j => (⟨i,j⟩ : gradedBasisIndex V)) (fun _ _ h => by cases h; rfl)

theorem finite_graded_component (V : GradedObject ℤ (ModuleCat.{0} k))
    [Finite (gradedBasisIndex V)] (i : ℤ) : Module.Finite k (V i) := by
  letI := finite_graded_component_basis V i
  exact Module.Finite.of_basis (Module.Free.chooseBasis k (V i))

def finiteGradedBasis (V : GradedObject ℤ (ModuleCat.{0} k)) [Finite (gradedBasisIndex V)] (i : ℤ) :
    Basis (Fin (Module.finrank k (V i))) k (V i) := by
  letI := finite_graded_component V i
  exact Module.finBasis k _

theorem finite_graded_rank_support (V : GradedObject ℤ (ModuleCat.{0} k))
    [Finite (gradedBasisIndex V)] : Set.Finite (Function.support (fun i => Module.finrank k (V i))) := by
  classical
  letI (i : ℤ) := finite_graded_component V i
  apply (Set.finite_range (fun s : gradedBasisIndex V => s.1)).subset
  intro i hi
  have hn : Nonempty (Module.Free.ChooseBasisIndex k (V i)) := by
    by_contra hn
    letI : IsEmpty (Module.Free.ChooseBasisIndex k (V i)) := not_nonempty_iff.mp hn
    apply hi
    change Module.finrank k (V i)=0
    rw [Module.finrank_eq_card_chooseBasisIndex]
    simp
  obtain ⟨j⟩ := hn
  exact ⟨⟨i,j⟩,rfl⟩

theorem compact_graded_finite_model (V : GradedObject ℤ (ModuleCat.{0} k))
    (hV : MaoLuCompact.IsCompact.{1,0,0} V) :
    ∃ r : ℤ→ℕ, Nonempty (∀ i : ℤ, Basis (Fin (r i)) k (V i)) ∧ Set.Finite (Function.support r) := by
  letI := compact_graded_basis_finite V hV
  exact ⟨fun i => Module.finrank k (V i),⟨finiteGradedBasis V⟩,finite_graded_rank_support V⟩

end
end MaoLuFieldModels
