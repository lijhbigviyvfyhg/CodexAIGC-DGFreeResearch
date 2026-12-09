import MaoLuFieldModels

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

def FiniteCoproductMap {I : Type w} (Y : I→C) {X : C} (f : X⟶∐ Y) : Prop :=
  ∃ t : Finset I, ∃ g : ∀ i, X⟶Y i, f=∑ i∈t, g i≫Sigma.ι Y i

theorem finiteCoproductMap_zero {I : Type w} (Y : I→C) (X : C) :
    FiniteCoproductMap Y (0 : X⟶∐ Y) := by
  exact ⟨∅,fun _ => 0,by simp⟩

theorem finiteCoproductMap_add {I : Type w} {Y : I→C} {X : C} {f g : X⟶∐ Y}
    (hf : FiniteCoproductMap Y f) (hg : FiniteCoproductMap Y g) :
    FiniteCoproductMap Y (f+g) := by
  classical
  obtain ⟨s,a,ha⟩ := hf
  obtain ⟨t,b,hb⟩ := hg
  refine ⟨s∪t,fun i => (if i∈s then a i else 0)+(if i∈t then b i else 0),?_⟩
  have hs : ∑ i∈s∪t, (if i∈s then a i else 0)≫Sigma.ι Y i=
      ∑ i∈s, a i≫Sigma.ι Y i := by
    rw [←Finset.sum_subset Finset.subset_union_left]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos hi]
    · intro i _ hi
      rw [if_neg hi,zero_comp]
  have ht : ∑ i∈s∪t, (if i∈t then b i else 0)≫Sigma.ι Y i=
      ∑ i∈t, b i≫Sigma.ι Y i := by
    rw [←Finset.sum_subset Finset.subset_union_right]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos hi]
    · intro i _ hi
      rw [if_neg hi,zero_comp]
  simp only [Preadditive.add_comp,Finset.sum_add_distrib,hs,ht,ha,hb]

theorem finiteCoproductMap_precomp {I : Type w} {Y : I→C} {X Z : C}
    (a : X⟶Z) {f : Z⟶∐ Y} (hf : FiniteCoproductMap Y f) :
    FiniteCoproductMap Y (a≫f) := by
  obtain ⟨t,g,hg⟩ := hf
  refine ⟨t,fun i => a≫g i,?_⟩
  rw [hg,Preadditive.comp_sum]
  simp only [Category.assoc]

def coproductProjection {I : Type w} (Y : I→C) (i : I) : ∐ Y⟶Y i := by
  classical
  exact Sigma.desc (fun j => if h : j=i then eqToHom (congrArg Y h) else 0)

theorem coproduct_inj_projection {I : Type w} (Y : I→C) (j i : I) :
    Sigma.ι Y j≫coproductProjection Y i=
      if h : j=i then eqToHom (congrArg Y h) else 0 := by
  classical
  exact Sigma.ι_desc _ _

theorem finiteCoproductMap_coordinates {I : Type w} {Y : I→C} {X : C}
    (f : X⟶∐ Y) (s : Finset I) (g : ∀ i, X⟶Y i)
    (hf : f=∑ i∈s, g i≫Sigma.ι Y i) :
    f=∑ i∈s, (f≫coproductProjection Y i)≫Sigma.ι Y i := by
  classical
  conv_lhs => rw [hf]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  rw [hf,Preadditive.sum_comp]
  simp only [Category.assoc,coproduct_inj_projection]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [dif_neg hji,comp_zero]
  · exact fun h => (h hi).elim

end
end MaoLuFiniteCells
