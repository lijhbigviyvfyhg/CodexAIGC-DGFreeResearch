import MaoLuExactModels.CompactTelescope
import MaoLuExactModels.SequenceStage

namespace MaoLuExactModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (P : ℕ→C) (c : Cofan P) (hc : IsColimit c) (a : ∀ n, P n⟶P (n+1))
  (d : c.pt⟶c.pt) (hd : ∀ n, c.inj n≫d=c.inj n-a n≫c.inj (n+1))

include hc hd in
theorem compact_telescope_stage_factor {Z X : C} (b : c.pt⟶Z) (e : Z⟶c.pt⟦(1 : ℤ)⟧)
    (hT : Triangle.mk d b e∈distTriang C) (hX : MaoLuCompact.IsCompact.{u,v,0} X) (f : X⟶Z) :
    ∃ n, ∃ g : X⟶P n, f=g≫c.inj n≫b := by
  obtain ⟨t,g,hg⟩ := compact_telescope_finite_factor P c hc a d hd b e hT hX f
  have hb (n : ℕ) : a n≫(c.inj (n+1)≫b)=c.inj n≫b := by
    have h := congrArg (fun z => c.inj n≫z) (comp_distTriang_mor_zero₁₂ (Triangle.mk d b e) hT)
    dsimp only at h
    change c.inj n≫(d≫b)=c.inj n≫(0 : c.pt⟶Z) at h
    rw [←Category.assoc,hd,Preadditive.sub_comp,comp_zero,Category.assoc] at h
    exact (sub_eq_zero.mp h).symm
  obtain ⟨n,s,hs⟩ := finite_sequence_sum_factors_stage P a (fun n => c.inj n≫b) hb t g
  exact ⟨n,s,hg.trans hs⟩

include hc hd in
theorem compact_telescope_stage_retract {X : C} (b : c.pt⟶X) (e : X⟶c.pt⟦(1 : ℤ)⟧)
    (hT : Triangle.mk d b e∈distTriang C) (hX : MaoLuCompact.IsCompact.{u,v,0} X) :
    ∃ n, ∃ g : X⟶P n, g≫c.inj n≫b=𝟙 X := by
  obtain ⟨n,g,hg⟩ := compact_telescope_stage_factor P c hc a d hd b e hT hX (𝟙 X)
  exact ⟨n,g,hg.symm⟩

end
end MaoLuExactModels
