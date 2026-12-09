import MaoLuCompact.Category

namespace MaoLuCompact
open CategoryTheory Limits
open scoped DirectSum
noncomputable section
universe u v
variable {R : Type u} [Ring R] {S : Type v}

/-- Every element in an actual module coproduct has finite support, expressed
using any compatible family of coordinate projections and all larger finite sets. -/
theorem cofan_element_finite (M : S → ModuleCat.{max u v} R) (c : Cofan M) (hc : IsColimit c)
    (π : ∀ s, c.pt ⟶ M s) (hself : ∀ s, c.inj s ≫ π s=𝟙 (M s))
    (hother : ∀ s t, s≠t → c.inj s ≫ π t=0) (x : c.pt) :
    ∃ support : Finset S, ∀ t : Finset S, support ⊆ t → ∑ s ∈ t, c.inj s (π s x)=x := by
  classical
  let e : ModuleCat.of R (⨁ s, M s) ≅ c.pt :=
    (ModuleCat.coproductCoconeIsColimit M).coconePointUniqueUpToIso hc
  have he (s : S) : ModuleCat.ofHom (DirectSum.lof R S (fun s => M s) s) ≫ e.hom=c.inj s :=
    (ModuleCat.coproductCoconeIsColimit M).comp_coconePointUniqueUpToIso_hom hc ⟨s⟩
  have he_apply (s : S) (a : M s) : e.hom (DirectSum.lof R S (fun s => M s) s a)=c.inj s a :=
    congrArg (fun f : M s ⟶ c.pt => f a) (he s)
  have hp (i : S) : e.hom ≫ π i=ModuleCat.ofHom (DirectSum.component R S (fun s => M s) i) := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro s
    apply LinearMap.ext
    intro a
    change π i (e.hom (DirectSum.lof R S (fun s => M s) s a))=
      DirectSum.component R S (fun s => M s) i (DirectSum.lof R S (fun s => M s) s a)
    rw [he_apply,DirectSum.component.of]
    split_ifs with h
    · subst s
      exact congrArg (fun f : M i ⟶ M i => f a) (hself i)
    · exact congrArg (fun f : M s ⟶ M i => f a) (hother s i h)
  let d : ⨁ s, M s := e.inv x
  have hx : e.hom d=x := congrArg (fun f : c.pt ⟶ c.pt => f x) e.inv_hom_id
  have hpx (i : S) : π i x=d i := by
    have h := congrArg (fun f : ModuleCat.of R (⨁ s, M s) ⟶ M i => f d) (hp i)
    change π i (e.hom d)=d i at h
    rwa [hx] at h
  have hd : (∑ s ∈ d.support, DirectSum.lof R S (fun s => M s) s (d s))=d :=
    DirectSum.sum_support_of d
  have hs : (∑ s ∈ d.support, c.inj s (π s x))=x := by
    have h := congrArg (fun y : ⨁ s, M s => e.hom y) hd
    change e.hom (∑ s ∈ d.support, DirectSum.lof R S (fun s => M s) s (d s))=e.hom d at h
    rw [map_sum,hx] at h
    simp_rw [he_apply] at h
    simpa only [hpx] using h
  refine ⟨d.support,fun t ht => ?_⟩
  calc
    (∑ s ∈ t, c.inj s (π s x))=∑ s ∈ d.support, c.inj s (π s x) := by
      symm
      apply Finset.sum_subset ht
      intro s _ hs
      have hz : d s=0 := DFinsupp.notMem_support_iff.mp hs
      rw [hpx,hz,map_zero]
    _=x := hs

end
end MaoLuCompact
