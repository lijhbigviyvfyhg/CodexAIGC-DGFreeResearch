import MaoLuExactModels.SequenceDifference
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

namespace MaoLuExactModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (P : ℕ→C) (c : Cofan P) (hc : IsColimit c) (a : ∀ n, P n⟶P (n+1))
  (d : c.pt⟶c.pt) (hd : ∀ n, c.inj n≫d=c.inj n-a n≫c.inj (n+1))

include hc hd in
theorem compact_telescope_finite_factor {Z X : C} (b : c.pt⟶Z) (e : Z⟶c.pt⟦(1 : ℤ)⟧)
    (hT : Triangle.mk d b e∈distTriang C) (hX : MaoLuCompact.IsCompact.{u,v,0} X) (f : X⟶Z) :
    ∃ t : Finset ℕ, ∃ g : ∀ n, X⟶P n, f=∑ n∈t, g n≫c.inj n≫b := by
  classical
  let F := shiftFunctor C (1 : ℤ)
  let P' : ℕ→C := fun n => F.obj (P n)
  let c' : Cofan P' := Cofan.mk (F.obj c.pt) (fun n => F.map (c.inj n))
  let hc' : IsColimit c' := isColimitCofanMkObjOfIsColimit F P c.inj hc
  have hd' (n : ℕ) : c'.inj n≫F.map d=c'.inj n-F.map (a n)≫c'.inj (n+1) := by
    change F.map (c.inj n)≫F.map d=F.map (c.inj n)-F.map (a n)≫F.map (c.inj (n+1))
    rw [←F.map_comp,hd,F.map_sub,F.map_comp]
  have hz : (f≫e)≫F.map d=0 := by
    rw [Category.assoc]
    change f≫((Triangle.mk d b e).mor₃≫((Triangle.mk d b e).mor₁)⟦(1 : ℤ)⟧')=0
    rw [comp_distTriang_mor_zero₃₁ _ hT,comp_zero]
  have hb : f≫e=0 := compact_sequenceDifference_kernel P' c' hc' (fun n => F.map (a n)) (F.map d) hd' hX (f≫e) hz
  obtain ⟨g,hg⟩ := Triangle.coyoneda_exact₃ _ hT f hb
  obtain ⟨t,s,hs⟩ := compact_finite_support_cofan P c hc hX g
  refine ⟨t,s,?_⟩
  rw [hg,hs,Preadditive.sum_comp]
  simp only [Category.assoc]
  rfl

end
end MaoLuExactModels
