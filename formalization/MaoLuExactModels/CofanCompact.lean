import MaoLuTiltingAction.CompactTransport

namespace MaoLuExactModels
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
  (P : ℕ→C) (c : Cofan P) (hc : IsColimit c)

def cofanProjection (n : ℕ) : c.pt⟶P n := by
  classical
  exact hc.desc (Cofan.mk (P n) (fun i => if h : i=n then eqToHom (congrArg P h) else 0))

theorem cofan_inj_projection (i n : ℕ) : c.inj i≫cofanProjection P c hc n=
    if h : i=n then eqToHom (congrArg P h) else 0 := by
  classical
  exact Cofan.IsColimit.inj_desc _ hc i

@[simp] theorem cofan_inj_projection_self (n : ℕ) : c.inj n≫cofanProjection P c hc n=𝟙 (P n) := by
  classical
  simp [cofan_inj_projection]

theorem cofan_inj_projection_other (i n : ℕ) (h : i≠n) : c.inj i≫cofanProjection P c hc n=0 := by
  classical
  rw [cofan_inj_projection,dif_neg h]

include hc in
theorem compact_finite_support_cofan {X : C} (hX : MaoLuCompact.IsCompact.{u,v,0} X) (f : X⟶c.pt) :
    ∃ t : Finset ℕ, ∃ g : ∀ n, X⟶P n, f=∑ n∈t, g n≫c.inj n := by
  classical
  let e : c.pt≅∐ P := hc.coconePointUniqueUpToIso (coproductIsCoproduct P)
  have hι (n : ℕ) : c.inj n≫e.hom=Sigma.ι P n :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hc (coproductIsCoproduct P) ⟨n⟩
  obtain ⟨t,g,hg⟩ := hX ℕ P (f≫e.hom)
  refine ⟨t,g,?_⟩
  apply (cancel_mono e.hom).mp
  rw [hg]
  simp only [Preadditive.sum_comp,Category.assoc,hι]

theorem finite_support_cofan_coefficient {X : C} (f : X⟶c.pt) (t : Finset ℕ)
    (g : ∀ n, X⟶P n) (hf : f=∑ n∈t, g n≫c.inj n) (i : ℕ) (hi : i∈t) :
    f≫cofanProjection P c hc i=g i := by
  classical
  rw [hf,Preadditive.sum_comp]
  simp only [Category.assoc,cofan_inj_projection]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp only [dif_neg hji,comp_zero]
  · intro h
    exact (h hi).elim

theorem compact_cofan_eq_zero_of_projections {X : C} (hX : MaoLuCompact.IsCompact.{u,v,0} X)
    (f : X⟶c.pt) (hf : ∀ n, f≫cofanProjection P c hc n=0) : f=0 := by
  classical
  obtain ⟨t,g,hg⟩ := compact_finite_support_cofan P c hc hX f
  rw [hg]
  apply Finset.sum_eq_zero
  intro i hi
  have hgi : g i=0 := (finite_support_cofan_coefficient P c hc f t g hg i hi).symm.trans (hf i)
  rw [hgi,zero_comp]

end
end MaoLuExactModels
