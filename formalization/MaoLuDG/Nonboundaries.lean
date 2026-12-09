import MaoLuDG.Coefficients
import MaoLuDG.PaperCycles
import Mathlib.LinearAlgebra.Quotient.Basic

namespace MaoLuDG
open CodexAIGC KoszulSparseDerivation
variable {R : Type} [CommRing R]

@[simp] theorem wordCoeff_gen (w : List (Fin 3)) (a : Fin 3) :
    wordCoeff w (gen R a) = if [a] = w then 1 else 0 := by
  simpa [gen] using (wordCoeff_word (R:=R) w [a])

@[simp] theorem wordCoeff_gen_mul (w : List (Fin 3)) (a b : Fin 3) :
    wordCoeff w (gen R a*gen R b) = if [a,b] = w then 1 else 0 := by
  simpa [gen] using (wordCoeff_word (R:=R) w [a,b])

theorem z_not_boundary1 [Nontrivial R] : gen R 2 ∉ LinearMap.range (d1 R) := by
  intro h
  have hz := wordCoeff_range_freeD_eq_zero allOdd (delta1 R) delta1_quadratic [2] (by decide)
    (by intro a; fin_cases a <;> simp [delta1,KoszulSparseDerivation.singleton,coeff]) h
  simpa using hz

theorem z_not_boundary2 [Nontrivial R] : gen R 2 ∉ LinearMap.range (d2 R) := by
  intro h
  have hz := wordCoeff_range_freeD_eq_zero allOdd (delta2 R) delta2_quadratic [2] (by decide)
    (by intro a; fin_cases a <;> simp [delta2,KoszulSparseDerivation.singleton,coeff]) h
  simpa using hz

theorem cycle1_not_boundary [Nontrivial R] : cycle1 R ∉ LinearMap.range (d1 R) := by
  intro h
  have hz := wordCoeff_range_freeD_eq_zero allOdd (delta1 R) delta1_quadratic [0,2] (by decide)
    (by intro a; fin_cases a <;> simp [delta1,KoszulSparseDerivation.singleton,coeff]) h
  simpa [cycle1,map_add] using hz

theorem cycle2_not_boundary [Nontrivial R] : cycle2 R ∉ LinearMap.range (d2 R) := by
  intro h
  have hz := wordCoeff_range_freeD_eq_zero allOdd (delta2 R) delta2_quadratic [0,0] (by decide)
    (by intro a; fin_cases a <;> simp [delta2,KoszulSparseDerivation.singleton,coeff]) h
  simpa [cycle2,map_add] using hz

/-- The genuine kernel/image quotient module. Its algebra structure and full graded-ring
identification are separate future work. The examples satisfy the required image ≤ kernel. -/
def boundariesInCycles (d : PaperAlgebra R →ₗ[R] PaperAlgebra R) :
    Submodule R (LinearMap.ker d) := (LinearMap.range d).comap (LinearMap.ker d).subtype

abbrev TotalCohomology (d : PaperAlgebra R →ₗ[R] PaperAlgebra R) :=
  LinearMap.ker d ⧸ boundariesInCycles d

def cycleClass (d : PaperAlgebra R →ₗ[R] PaperAlgebra R) (x : PaperAlgebra R)
    (hx : d x = 0) : TotalCohomology d := Submodule.Quotient.mk ⟨x,hx⟩

theorem cycleClass_eq_zero_iff (d : PaperAlgebra R →ₗ[R] PaperAlgebra R)
    (x : PaperAlgebra R) (hx : d x = 0) :
    cycleClass d x hx = 0 ↔ x ∈ LinearMap.range d := Submodule.Quotient.mk_eq_zero _

theorem d1_range_le_ker : LinearMap.range (d1 R) ≤ LinearMap.ker (d1 R) := by
  rintro _ ⟨x,rfl⟩
  exact d1_square_zero x

theorem d2_range_le_ker : LinearMap.range (d2 R) ≤ LinearMap.ker (d2 R) := by
  rintro _ ⟨x,rfl⟩
  exact d2_square_zero x

theorem z_class1_ne_zero [Nontrivial R] : cycleClass (d1 R) (gen R 2) d1_gen2 ≠ 0 :=
  fun h => z_not_boundary1 ((cycleClass_eq_zero_iff _ _ _).mp h)

theorem z_class2_ne_zero [Nontrivial R] : cycleClass (d2 R) (gen R 2) d2_gen2 ≠ 0 :=
  fun h => z_not_boundary2 ((cycleClass_eq_zero_iff _ _ _).mp h)

theorem cycle1_class_ne_zero [Nontrivial R] : cycleClass (d1 R) (cycle1 R) cycle1_closed ≠ 0 :=
  fun h => cycle1_not_boundary ((cycleClass_eq_zero_iff _ _ _).mp h)

theorem cycle2_class_ne_zero [Nontrivial R] : cycleClass (d2 R) (cycle2 R) cycle2_closed ≠ 0 :=
  fun h => cycle2_not_boundary ((cycleClass_eq_zero_iff _ _ _).mp h)

end MaoLuDG
