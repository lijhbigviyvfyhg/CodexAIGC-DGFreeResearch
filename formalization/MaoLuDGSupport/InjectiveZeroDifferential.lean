import DGAlgebra.ProjectiveZeroDifferential
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

universe u v
open CategoryTheory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem homotopy_zero_of_injective_components {N I : CochainComplex C ℤ}
    [∀ i : ℤ, Injective (I.X i)] (hI : ∀ i j : ℤ, I.d i j = 0)
    (hN : ∀ i : ℤ, N.ExactAt i) (f : N ⟶ I) : Nonempty (Homotopy f 0) := by
  have hS (i : ℤ) : (N.sc' (i - 1) i (i + 1)).Exact :=
    (N.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp)).1 (hN i)
  have hf (i : ℤ) : N.d (i - 1) i ≫ f.f i = 0 := by
    rw [← f.comm, hI, Limits.comp_zero]
  let t (i : ℤ) : N.X (i + 1) ⟶ I.X i := (hS i).descToInjective (f.f i) (hf i)
  let s (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel j i) : N.X i ⟶ I.X j :=
    (N.XIsoOfEq (show i = j + 1 by change j + 1 = i at hij; omega)).hom ≫ t j
  have hs : Homotopy.nullHomotopicMap' s = f := by
    ext i
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)
      (show (ComplexShape.up ℤ).Rel i (i + 1) by simp), hI, Limits.comp_zero, add_zero]
    dsimp only [s]
    simp only [XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
    exact (hS i).comp_descToInjective (f.f i) (hf i)
  exact ⟨hs ▸ Homotopy.nullHomotopy' s⟩

end DGAlgebra
