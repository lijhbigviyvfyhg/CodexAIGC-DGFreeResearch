import MaoLuFiniteCells.CompactSums
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
noncomputable section
universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem compact_shift {X : C} (hX : MaoLuCompact.IsCompact.{u,v,w} X) (n : ℤ) :
    MaoLuCompact.IsCompact.{u,v,w} (X⟦n⟧) := by
  let E := shiftEquiv C n
  letI : E.functor.Additive := inferInstanceAs ((shiftFunctor C n).Additive)
  exact MaoLuTiltingAction.compact_map_equivalence E hX

/-- Compactness is closed under actual distinguished cones. The proof uses
actual coproduct coordinate projections and actual triangle Hom exactness. -/
theorem compact_triangle_third (T : Triangle C) (hT : T∈distTriang C)
    (hA : MaoLuCompact.IsCompact.{u,v,w} T.obj₁)
    (hB : MaoLuCompact.IsCompact.{u,v,w} T.obj₂) :
    MaoLuCompact.IsCompact.{u,v,w} T.obj₃ := by
  classical
  intro I Y f
  obtain ⟨s,g,hg⟩ := hB I Y (T.mor₂≫f)
  have hc := finiteCoproductMap_coordinates (T.mor₂≫f) s g hg
  have hv (i : I) : T.mor₁≫((T.mor₂≫f)≫coproductProjection Y i)=0 := by
    rw [←Category.assoc,←Category.assoc,comp_distTriang_mor_zero₁₂ _ hT,zero_comp,zero_comp]
  let a (i : I) : T.obj₃⟶Y i := Classical.choose (T.yoneda_exact₂ hT _ (hv i))
  have ha (i : I) : T.mor₂≫a i=(T.mor₂≫f)≫coproductProjection Y i :=
    (Classical.choose_spec (T.yoneda_exact₂ hT _ (hv i))).symm
  let f₀ : T.obj₃⟶∐ Y := ∑ i∈s, a i≫Sigma.ι Y i
  have hzero : T.mor₂≫(f-f₀)=0 := by
    rw [Preadditive.comp_sub,sub_eq_zero]
    change T.mor₂≫f=T.mor₂≫∑ i∈s, a i≫Sigma.ι Y i
    rw [Preadditive.comp_sum]
    simpa only [←Category.assoc,ha] using hc
  obtain ⟨b,hb⟩ := T.yoneda_exact₃ hT (f-f₀) hzero
  have hbfin : FiniteCoproductMap Y b := compact_shift hA (1 : ℤ) I Y b
  have h₀ : FiniteCoproductMap Y f₀ := ⟨s,a,rfl⟩
  have hsum := finiteCoproductMap_add h₀ (finiteCoproductMap_precomp T.mor₃ hbfin)
  have heq : f₀+T.mor₃≫b=f := by rw [←hb]; abel
  rw [heq] at hsum
  exact hsum

end
end MaoLuFiniteCells
