import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso

/-!
# Complexes underlying differential graded modules

This initial module reuses mathlib's actual unbounded cochain complexes,
homology objects, homotopies and quasi-isomorphisms. It does not yet define
modules over a differential graded algebra.

The cohomological convention is `d : K.X n ⟶ K.X (n + 1)`.
-/

universe u v

open CategoryTheory HomologicalComplex

namespace DGAlgebra

variable (R : Type u) [CommRing R]

/-- An unbounded cochain complex of modules over the base ring. -/
abbrev Complex := CochainComplex (ModuleCat.{v} R) ℤ

variable {R} {K L M : Complex.{u, v} R}

/-- The cohomology module in degree `n`. -/
noncomputable abbrev cohomology (K : Complex.{u, v} R) (n : ℤ) := K.homology n

/-- Chain-homotopic maps induce identical maps on cohomology. -/
theorem cohomologyMap_eq_of_homotopy {f g : K ⟶ L} (h : Homotopy f g) (n : ℤ) :
    homologyMap f n = homologyMap g n :=
  h.homologyMap_eq n

/-- Being a quasi-isomorphism is invariant under chain homotopy. -/
theorem quasiIso_iff_of_homotopy {f g : K ⟶ L} (h : Homotopy f g) :
    QuasiIso f ↔ QuasiIso g := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap,
    h.homologyMap_eq]

/-- Homotopy inverse maps induce isomorphisms on cohomology. -/
theorem quasiIso_of_homotopy_inverse (f : K ⟶ L) (g : L ⟶ K)
    (hK : Homotopy (f ≫ g) (𝟙 K)) (hL : Homotopy (g ≫ f) (𝟙 L)) :
    QuasiIso f := by
  let e : HomotopyEquiv K L := ⟨f, g, hK, hL⟩
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (e.toHomologyIso n).isIso_hom

/-- Composition preserves quasi-isomorphisms. -/
theorem quasiIso_comp (f : K ⟶ L) (g : L ⟶ M)
    [QuasiIso f] [QuasiIso g] : QuasiIso (f ≫ g) :=
  inferInstance

/-- Two-out-of-three, cancelling the first quasi-isomorphism. -/
theorem quasiIso_cancel_left (f : K ⟶ L) (g : L ⟶ M) [QuasiIso f] :
    QuasiIso (f ≫ g) ↔ QuasiIso g :=
  _root_.quasiIso_iff_comp_left f g

/-- Two-out-of-three, cancelling the second quasi-isomorphism. -/
theorem quasiIso_cancel_right (f : K ⟶ L) (g : L ⟶ M) [QuasiIso g] :
    QuasiIso (f ≫ g) ↔ QuasiIso f :=
  _root_.quasiIso_iff_comp_right f g

end DGAlgebra
