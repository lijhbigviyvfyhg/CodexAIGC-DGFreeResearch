import MaoLuFiniteCohomology.OriginalTail
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits DGAlgebra MaoLuDG MaoLuExt HomologicalComplex
noncomputable section
variable {k : Type} [Field k] {D : DGData k}

theorem exactAt_concrete (K : CochainComplex (ModuleCat k) ℤ) (q : ℤ) :
    K.ExactAt q ↔ ∀ x : K.X q, K.d q (q + 1) x = 0 →
      ∃ y : K.X (q - 1), K.d (q - 1) q y = x := by
  rw [exactAt_iff' K (q - 1) q (q + 1) (by simp) (by simp)]
  exact ShortComplex.moduleCat_exact_iff _

theorem exactAt_concrete_succ (K : CochainComplex (ModuleCat k) ℤ) (N : ℤ) :
    K.ExactAt (N + 1) ↔ ∀ x : K.X (N + 1), K.d (N + 1) (N + 2) x = 0 →
      ∃ y : K.X N, K.d N (N + 1) y = x := by
  rw [exactAt_iff' K N (N + 1) (N + 2) (by simp)
    ((ComplexShape.up ℤ).next_eq' (by change N + 1 + 1 = N + 2; omega))]
  exact ShortComplex.moduleCat_exact_iff _

theorem originalTail_exact (M : LeftModule (dgAlgebra D)) (N : ℤ)
    (S : Submodule k (M.X.X N)) (hS : IsCompl (LinearMap.ker (M.X.d N (N + 1)).hom) S)
    (hM : ∀ q : ℤ, N < q → M.X.ExactAt q) :
    ∀ q : ℤ, (originalTail M N S).complex.ExactAt q := by
  intro q
  let T := originalTail M N S
  by_cases hq : q < N
  · apply (exactAt_concrete T.complex q).2
    intro x hx
    have hx0 : x = 0 := by
      apply Subtype.ext
      have hz (y : M.X.X q) (hy : y ∈ T.component q) : y = 0 := by
        change y ∈ (originalTail M N S).component q at hy
        rwa [originalTail_below M N S hq, Submodule.mem_bot] at hy
      exact hz x.val x.property
    exact ⟨0, by rw [map_zero, hx0]⟩
  by_cases hqN : q = N
  · subst q
    apply (exactAt_concrete T.complex N).2
    intro x hx
    have hxS : x.val ∈ S := by
      have hm (y : M.X.X N) : y ∈ T.component N ↔ y ∈ S := by
        change y ∈ (originalTail M N S).component N ↔ y ∈ S
        rw [originalTail_at]
      exact (hm x.val).1 x.property
    have hxker : x.val ∈ LinearMap.ker (M.X.d N (N + 1)).hom := by
      exact congrArg Subtype.val hx
    have hx0 : x = 0 := by
      apply Subtype.ext
      have hb : x.val ∈ LinearMap.ker (M.X.d N (N + 1)).hom ⊓ S := ⟨hxker, hxS⟩
      rw [hS.inf_eq_bot, Submodule.mem_bot] at hb
      exact hb
    exact ⟨0, by rw [map_zero, hx0]⟩
  have hNq : N < q := by omega
  by_cases hs : q = N + 1
  · subst q
    apply (exactAt_concrete_succ T.complex N).2
    intro x hx
    have hxM : M.X.d (N + 1) (N + 2) x.val = 0 := congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := (exactAt_concrete_succ M.X N).1 (hM (N + 1) (by omega)) x.val hxM
    have hySup : y ∈ LinearMap.ker (M.X.d N (N + 1)).hom ⊔ S := by rw [hS.sup_eq_top]; trivial
    obtain ⟨z, hz, s, hsS, hzs⟩ := Submodule.mem_sup.1 hySup
    have hsT : s ∈ T.component N := by change s ∈ (originalTail M N S).component N; rwa [originalTail_at]
    refine ⟨⟨s, hsT⟩, ?_⟩
    apply Subtype.ext
    change M.X.d N (N + 1) s = x.val
    change M.X.d N (N + 1) z = 0 at hz
    rw [← hy, ← hzs, map_add, hz, zero_add]
  · apply (exactAt_concrete T.complex q).2
    intro x hx
    have hxM : M.X.d q (q + 1) x.val = 0 := congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := (exactAt_concrete M.X q).1 (hM q hNq) x.val hxM
    have hyT : y ∈ T.component (q - 1) := by
      change y ∈ (originalTail M N S).component (q - 1)
      rw [originalTail_above M N S (show N < q - 1 by omega)]
      trivial
    exact ⟨⟨y, hyT⟩, Subtype.ext hy⟩

end
end MaoLuFiniteCohomology
