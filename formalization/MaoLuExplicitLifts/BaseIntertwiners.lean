import MaoLuExplicitLifts.PaperResolutionMaps

namespace MaoLuExplicitLifts
open MaoLuDG MaoLuExt MaoLuResolution CategoryTheory HomologicalComplex MonoidalCategory DGAlgebra
noncomputable section
variable {R : Type} [CommRing R]

def intertwiningSubalgebra {E V W : Type} [Ring E] [Algebra R E]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ₁ : E →ₐ[R] Module.End R V) (ρ₂ : E →ₐ[R] Module.End R W) (G : V →ₗ[R] W) : Subalgebra R E where
  carrier := {s | ∀ v, G (ρ₁ s v) = ρ₂ s (G v)}
  zero_mem' := by intro v; simp
  one_mem' := by intro v; simp
  add_mem' {s t} hs ht := by
    change ∀ v, G (ρ₁ s v) = ρ₂ s (G v) at hs
    change ∀ v, G (ρ₁ t v) = ρ₂ t (G v) at ht
    intro v
    simp only [map_add, LinearMap.add_apply, hs, ht]
  mul_mem' {s t} hs ht := by
    change ∀ v, G (ρ₁ s v) = ρ₂ s (G v) at hs
    change ∀ v, G (ρ₁ t v) = ρ₂ t (G v) at ht
    intro v
    simp only [map_mul, Module.End.mul_apply, hs, ht]
  algebraMap_mem' r := by
    intro v
    rw [ρ₁.commutes, ρ₂.commutes]
    exact G.map_smul r v

theorem truncated_intertwining_of_root {n : ℕ} {V W : Type}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ₁ : Truncated R n →ₐ[R] Module.End R V) (ρ₂ : Truncated R n →ₐ[R] Module.End R W)
    (G : V →ₗ[R] W)
    (h : ∀ v, G (ρ₁ (AdjoinRoot.root ((Polynomial.X : Polynomial R)^n)) v) =
      ρ₂ (AdjoinRoot.root ((Polynomial.X : Polynomial R)^n)) (G v)) :
    ∀ s v, G (ρ₁ s v) = ρ₂ s (G v) := by
  let S := intertwiningSubalgebra ρ₁ ρ₂ G
  have hgen : Algebra.adjoin R ({AdjoinRoot.root ((Polynomial.X : Polynomial R)^n)} : Set (Truncated R n)) ≤ S :=
    Algebra.adjoin_le (by
      intro s hs
      rcases Set.mem_singleton_iff.mp hs with rfl
      exact h)
  rw [AdjoinRoot.adjoinRoot_eq_top] at hgen
  intro s v
  exact hgen (show s ∈ (⊤ : Subalgebra R (Truncated R n)) from trivial) v

def zeroEndBaseRepresentation {D : DGData R} {n : ℕ} (S : FiniteSemiFree D n) :
    zeroEnd S →ₐ[R] Module.End R (F R n) where
  toFun f := f.val.restrictScalars R
  map_zero' := by apply LinearMap.ext; intro v; rfl
  map_one' := by apply LinearMap.ext; intro v; rfl
  map_add' f g := by apply LinearMap.ext; intro v; rfl
  map_mul' f g := by apply LinearMap.ext; intro v; rfl
  commutes' r := by apply LinearMap.ext; intro v; rfl

theorem shift_component (n : ℕ) (z : F R n) (i : Fin n) :
    shift R n z i = if h : i.val+1<n then z ⟨i.val+1,h⟩ else 0 := rfl

theorem triangularVector1_intertwines_shift (a b : R) (z : F R 3) :
    triangularVector1 a b (a • shift R 3 z + b • ((shift R 3)^2) z) =
      shift R 3 (triangularVector1 a b z) := by
  funext i
  fin_cases i <;> simp [triangularVector1, triangularVector1Fun, shift_component, shift_pow, Pi.smul_apply,
    map_add, map_smul, smul_add, smul_smul] <;> module

theorem triangularVector2_intertwines_shift (a b c : R) (z : F R 4) :
    triangularVector2 a b c (a • shift R 4 z + b • ((shift R 4)^2) z + c • ((shift R 4)^3) z) =
      shift R 4 (triangularVector2 a b c z) := by
  funext i
  fin_cases i <;> simp [triangularVector2, triangularVector2Fun, shift_component, shift_pow, Pi.smul_apply,
    map_add, map_smul, smul_add, smul_smul] <;> module

end
end MaoLuExplicitLifts
