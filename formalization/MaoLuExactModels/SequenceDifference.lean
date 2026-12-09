import MaoLuExactModels.CofanCompact

namespace MaoLuExactModels
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
  (P : ℕ→C) (c : Cofan P) (hc : IsColimit c) (a : ∀ n, P n⟶P (n+1))
  (d : c.pt⟶c.pt) (hd : ∀ n, c.inj n≫d=c.inj n-a n≫c.inj (n+1))

include hc hd in
theorem sequenceDifference_projection_zero : d≫cofanProjection P c hc 0=cofanProjection P c hc 0 := by
  apply Cofan.IsColimit.hom_ext hc
  intro i
  rw [←Category.assoc,hd,Preadditive.sub_comp,Category.assoc,
    cofan_inj_projection_other P c hc (i+1) 0 (by omega),comp_zero,sub_zero]

include hc hd in
theorem sequenceDifference_projection_succ (n : ℕ) :
    d≫cofanProjection P c hc (n+1)=cofanProjection P c hc (n+1)-cofanProjection P c hc n≫a n := by
  apply Cofan.IsColimit.hom_ext hc
  intro i
  rw [←Category.assoc,hd,Preadditive.sub_comp,Preadditive.comp_sub,←Category.assoc]
  congr 1
  by_cases hi : i=n
  · subst i
    rw [Category.assoc,cofan_inj_projection_self,cofan_inj_projection_self,
      Category.id_comp,Category.comp_id]
  · rw [Category.assoc,cofan_inj_projection_other P c hc (i+1) (n+1) (by omega),comp_zero,
      cofan_inj_projection_other P c hc i n hi,zero_comp]

include hc hd in
theorem sequenceDifference_kernel_projections {X : C} (f : X⟶c.pt) (hf : f≫d=0) :
    ∀ n, f≫cofanProjection P c hc n=0 := by
  intro n
  induction n with
  | zero =>
      have h := congrArg (fun g => g≫cofanProjection P c hc 0) hf
      dsimp only at h
      rw [Category.assoc,sequenceDifference_projection_zero P c hc a d hd,zero_comp] at h
      exact h
  | succ n ih =>
      have h := congrArg (fun g => g≫cofanProjection P c hc (n+1)) hf
      dsimp only at h
      rw [Category.assoc,sequenceDifference_projection_succ P c hc a d hd n,
        Preadditive.comp_sub,←Category.assoc,ih,zero_comp,zero_comp,sub_zero] at h
      exact h

include hc hd in
theorem compact_sequenceDifference_kernel {X : C} (hX : MaoLuCompact.IsCompact.{u,v,0} X)
    (f : X⟶c.pt) (hf : f≫d=0) : f=0 :=
  compact_cofan_eq_zero_of_projections P c hc hX f (sequenceDifference_kernel_projections P c hc a d hd f hf)

include hc hd in
theorem compact_sequenceDifference_injective {X : C} (hX : MaoLuCompact.IsCompact.{u,v,0} X) :
    Function.Injective (fun f : X⟶c.pt => f≫d) := by
  intro f g hfg
  change f≫d=g≫d at hfg
  apply sub_eq_zero.mp
  apply compact_sequenceDifference_kernel P c hc a d hd hX (f-g)
  rw [Preadditive.sub_comp,hfg,sub_self]

end
end MaoLuExactModels
