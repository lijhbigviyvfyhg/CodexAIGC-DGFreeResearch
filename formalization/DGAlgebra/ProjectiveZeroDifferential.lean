import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-! Maps from complexes of projectives with zero differential to acyclic complexes are null homotopic. -/

universe u v

open CategoryTheory HomologicalComplex

noncomputable section

namespace DGAlgebra

variable {C : Type u} [Category.{v} C] [Abelian C]

theorem homotopy_zero_of_projective_components {K N : CochainComplex C ℤ}
    [∀ i : ℤ, Projective (K.X i)] (hK : ∀ i j : ℤ, K.d i j = 0)
    (hN : ∀ i : ℤ, N.ExactAt i) (f : K ⟶ N) : Nonempty (Homotopy f 0) := by
  have hS (i : ℤ) : (N.sc' (i - 1) i (i + 1)).Exact :=
    (N.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp)).1 (hN i)
  have hf (i : ℤ) : f.f i ≫ N.d i (i + 1) = 0 := by
    rw [f.comm, hK, Limits.zero_comp]
  let t (i : ℤ) : K.X i ⟶ N.X (i - 1) := (hS i).liftFromProjective (f.f i) (hf i)
  let s (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel j i) : K.X i ⟶ N.X j :=
    t i ≫ (N.XIsoOfEq (show i - 1 = j by change j + 1 = i at hij; omega)).hom
  have hs : Homotopy.nullHomotopicMap' s = f := by
    ext i
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)
      (show (ComplexShape.up ℤ).Rel i (i + 1) by simp), hK, Limits.zero_comp, zero_add]
    dsimp only [s]
    simp only [XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
    exact (hS i).liftFromProjective_comp (f.f i) (hf i)
  exact ⟨hs ▸ Homotopy.nullHomotopy' s⟩

end DGAlgebra
