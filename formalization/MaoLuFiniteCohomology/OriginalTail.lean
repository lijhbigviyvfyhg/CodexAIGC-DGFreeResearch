import MaoLuKoszulGenerators
import MaoLuFiniteCohomology.Support.DGSubmodule
import MaoLuDG.WordLinear

namespace MaoLuFiniteCohomology
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt
noncomputable section
variable {k : Type} [CommRing k] {D : DGData k}

theorem original_negative_zero {i : ℤ} (hi : i < 0) (a : (dgAlgebra D).X.X i) : a = 0 := by
  apply Subtype.ext
  exact a.property.2 hi

theorem original_degreeZero_action (M : LeftModule (dgAlgebra D)) (p : ℤ)
    (a : (dgAlgebra D).X.X 0) (x : M.X.X p) :
    homogeneousAction M 0 p p (zero_add p) a x = wordCoeff [] a.val • x := by
  let e : zAlgPiece k 0 := ⟨1, (zDegree_nat 0 _).2 (by simpa using inDegree_scalar (R := k) (L := Fin 3) 1)⟩
  have ha : a = wordCoeff [] a.val • e := by
    apply Subtype.ext
    change a.val = wordCoeff [] a.val • (1 : MaoLuResolution.A k)
    exact (degree_zero_scalar a.property.1).trans (by simp [Algebra.smul_def])
  calc
    _ = homogeneousAction M 0 p p (zero_add p) (wordCoeff [] a.val • e) x :=
      congrArg (fun b => homogeneousAction M 0 p p (zero_add p) b x) ha
    _ = _ := by
      rw [map_smul]
      change wordCoeff [] a.val • homogeneousAction M 0 p p (zero_add p) e x = _
      rw [MaoLuExt.action_unit]

/-- A tail with an arbitrary degree-N subspace. Nonnegative degrees and the
scalar degree-zero action prove closure under the entire original algebra. -/
def originalTail (M : LeftModule (dgAlgebra D)) (N : ℤ)
    (S : Submodule k (M.X.X N)) : DGSubmodule M where
  component q := if h : q = N then h ▸ S else if N < q then ⊤ else ⊥
  differential_mem i j x hx := by
    classical
    by_cases hij : i + 1 = j
    · by_cases hi : i < N
      · have hx0 : x = 0 := by simpa [show i ≠ N by omega, show ¬N < i by omega] using hx
        rw [hx0, map_zero]
        exact (if h : j = N then h ▸ S else if N < j then ⊤ else ⊥).zero_mem
      · have hNj : N < j := by omega
        simp [show j ≠ N by omega, hNj]
    · rw [M.X.shape i j hij]
      change (0 : M.X.X i →ₗ[k] M.X.X j) x ∈ _
      rw [LinearMap.zero_apply]
      exact (if h : j = N then h ▸ S else if N < j then ⊤ else ⊥).zero_mem
  action_mem i p q h a x hx := by
    classical
    by_cases hi : i < 0
    · rw [original_negative_zero hi a, map_zero, LinearMap.zero_apply]
      exact (if h : q = N then h ▸ S else if N < q then ⊤ else ⊥).zero_mem
    by_cases hp : p < N
    · have hx0 : x = 0 := by simpa [show p ≠ N by omega, show ¬N < p by omega] using hx
      rw [hx0, map_zero]
      exact (if h : q = N then h ▸ S else if N < q then ⊤ else ⊥).zero_mem
    by_cases hq : N < q
    · simp [show q ≠ N by omega, hq]
    have hip : i = 0 ∧ p = N ∧ q = N := by omega
    rcases hip with ⟨hi0, hpN, hqN⟩
    subst i
    subst p
    subst q
    simp only [dif_pos rfl] at hx ⊢
    change homogeneousAction M 0 N N (zero_add N) a x ∈ S
    rw [original_degreeZero_action]
    exact S.smul_mem _ (by simpa using hx)

@[simp] theorem originalTail_at (M : LeftModule (dgAlgebra D)) (N : ℤ)
    (S : Submodule k (M.X.X N)) : (originalTail M N S).component N = S := by
  simp [originalTail]

@[simp] theorem originalTail_above (M : LeftModule (dgAlgebra D)) (N : ℤ)
    (S : Submodule k (M.X.X N)) {q : ℤ} (h : N < q) :
    (originalTail M N S).component q = ⊤ := by
  simp [originalTail, show q ≠ N by omega, h]

@[simp] theorem originalTail_below (M : LeftModule (dgAlgebra D)) (N : ℤ)
    (S : Submodule k (M.X.X N)) {q : ℤ} (h : q < N) :
    (originalTail M N S).component q = ⊥ := by
  simp [originalTail, show q ≠ N by omega, show ¬N < q by omega]

end
end MaoLuFiniteCohomology

