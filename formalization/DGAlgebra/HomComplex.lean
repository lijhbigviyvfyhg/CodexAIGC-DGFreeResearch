import DGAlgebra.Complexes
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Closed homogeneous maps and their composition

These are the morphism complexes underlying the usual DG category of
complexes over the base ring. We reuse mathlib's signed Hom differential.
The sign in the composition formula follows left-to-right categorical
composition; this convention matters when identifying endomorphism DG algebras.
-/

universe u v

open CategoryTheory CochainComplex.HomComplex

namespace DGAlgebra

variable {R : Type u} [CommRing R] {K L M : Complex.{u, v} R}

/-- A homogeneous base-linear map of degree `n`, without a closedness condition. -/
abbrev HomogeneousMap (K L : Complex.{u, v} R) (n : ℤ) := Cochain K L n

/-- Closedness for the signed Hom differential. -/
def IsClosed {n : ℤ} (f : HomogeneousMap K L n) : Prop := δ n (n + 1) f = 0

/-- A boundary in the signed Hom complex. -/
def IsBoundary {n : ℤ} (f : HomogeneousMap K L n) : Prop :=
  ∃ s : HomogeneousMap K L (n - 1), δ (n - 1) n s = f

/-- The signed Hom differential squares to zero. -/
theorem homDifferential_squared {n : ℤ} (f : HomogeneousMap K L n) :
    δ (n + 1) (n + 1 + 1) (δ n (n + 1) f) = 0 := δ_δ _ _ _ f

/-- A boundary is closed. -/
theorem isClosed_of_isBoundary {n : ℤ} {f : HomogeneousMap K L n}
    (h : IsBoundary f) : IsClosed f := by
  obtain ⟨s, rfl⟩ := h
  exact δ_δ _ _ _ s

/-- The composition of closed homogeneous maps is closed. -/
theorem isClosed_comp {p q : ℤ} {f : HomogeneousMap K L p}
    {g : HomogeneousMap L M q} (hf : IsClosed f) (hg : IsClosed g) :
    IsClosed (f.comp g rfl) := by
  unfold IsClosed at hf hg ⊢
  rw [δ_comp f g rfl (p + 1) (q + 1) (p + q + 1) rfl rfl rfl,
    hf, hg]
  simp

/-- Composing a closed map with a boundary is a boundary. -/
theorem isBoundary_comp_right {p q : ℤ} {f : HomogeneousMap K L p}
    {g : HomogeneousMap L M q} (hf : IsClosed f) (hg : IsBoundary g) :
    IsBoundary (f.comp g rfl) := by
  obtain ⟨t, rfl⟩ := hg
  refine ⟨f.comp t (by omega), ?_⟩
  rw [δ_comp f t (by omega) (p + 1) q (p + q) (by omega) rfl (by omega)]
  simp [IsClosed] at hf
  simp [hf]

/-- Composing a boundary with a closed map is a boundary. The inverse sign
below compensates for the sign in left-to-right composition. -/
theorem isBoundary_comp_left {p q : ℤ} {f : HomogeneousMap K L p}
    {g : HomogeneousMap L M q} (hf : IsBoundary f) (hg : IsClosed g) :
    IsBoundary (f.comp g rfl) := by
  obtain ⟨s, rfl⟩ := hf
  refine ⟨q.negOnePow⁻¹ • s.comp g (by omega), ?_⟩
  rw [δ_units_smul,
    δ_comp s g (by omega) p (q + 1) (p + q) (by omega) (by omega) rfl]
  simp [IsClosed] at hg
  simp [hg, smul_smul]

end DGAlgebra
