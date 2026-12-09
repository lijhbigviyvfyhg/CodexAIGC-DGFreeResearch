import MaoLu41.Coordinates
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace MaoLu41
variable {k : Type*} [Field k]

def matrix1 (g : G1 k) : Matrix (Fin 2) (Fin 2) k :=
  !![(g.a:k), b1 g; 0, (g.a:k)^2]
def matrix2 (g : G2 k) : Matrix (Fin 3) (Fin 3) k :=
  !![(g.a:k), b2 g, c2 g; 0, (g.a:k)^2, 2*(g.a:k)*b2 g; 0, 0, (g.a:k)^3]

@[simp] theorem matrix1_one : matrix1 (1 : G1 k) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matrix1,b1]
@[simp] theorem matrix2_one : matrix2 (1 : G2 k) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matrix2,b2,c2]

theorem matrix1_mul (g h : G1 k) : matrix1 (g*h) = matrix1 g * matrix1 h := by
  have ha : (g.a:k) ≠ 0 := Units.ne_zero _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matrix1,b1,Weighted.mul_x,Matrix.mul_apply,Fin.sum_univ_succ,Units.val_inv_eq_inv_val] <;>
    (try field_simp) <;> ring

theorem matrix2_mul (g h : G2 k) : matrix2 (g*h) = matrix2 g * matrix2 h := by
  have ha : (g.a:k) ≠ 0 := Units.ne_zero _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matrix2,b2,c2,Weighted.mul_x,weight2,Matrix.mul_apply,Fin.sum_univ_succ,Units.val_inv_eq_inv_val] <;>
    (try field_simp) <;> ring

def matrix1GL (g : G1 k) : Matrix.GeneralLinearGroup (Fin 2) k where
  val := matrix1 g
  inv := matrix1 g⁻¹
  val_inv := by rw [← matrix1_mul, mul_inv_cancel, matrix1_one]
  inv_val := by rw [← matrix1_mul, inv_mul_cancel, matrix1_one]
def matrix2GL (g : G2 k) : Matrix.GeneralLinearGroup (Fin 3) k where
  val := matrix2 g
  inv := matrix2 g⁻¹
  val_inv := by rw [← matrix2_mul, mul_inv_cancel, matrix2_one]
  inv_val := by rw [← matrix2_mul, inv_mul_cancel, matrix2_one]

def matrix1Hom : G1 k →* Matrix.GeneralLinearGroup (Fin 2) k where
  toFun := matrix1GL
  map_one' := Units.ext matrix1_one
  map_mul' g h := Units.ext (matrix1_mul g h)
def matrix2Hom : G2 k →* Matrix.GeneralLinearGroup (Fin 3) k where
  toFun := matrix2GL
  map_one' := Units.ext matrix2_one
  map_mul' g h := Units.ext (matrix2_mul g h)

theorem matrix1_injective : Function.Injective (matrix1Hom : G1 k → _) := by
  intro g h e
  have em : matrix1 g = matrix1 h := congrArg Units.val e
  have ha : g.a = h.a := Units.ext (congrArg (fun m => m 0 0) em)
  have hb : b1 g = b1 h := congrArg (fun m => m 0 1) em
  rw [← mk1_parameters g, ← mk1_parameters h, ha, hb]

theorem matrix2_injective : Function.Injective (matrix2Hom : G2 k → _) := by
  intro g h e
  have em : matrix2 g = matrix2 h := congrArg Units.val e
  have ha : g.a = h.a := Units.ext (congrArg (fun m => m 0 0) em)
  have hb : b2 g = b2 h := congrArg (fun m => m 0 1) em
  have hc : c2 g = c2 h := congrArg (fun m => m 0 2) em
  rw [← mk2_parameters g, ← mk2_parameters h, ha, hb, hc]

def matrixSubgroup1 : Subgroup (Matrix.GeneralLinearGroup (Fin 2) k) := matrix1Hom.range
def matrixSubgroup2 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) k) := matrix2Hom.range

noncomputable def matrix1Equiv : G1 k ≃* matrixSubgroup1 (k:=k) :=
  MulEquiv.ofBijective matrix1Hom.rangeRestrict
    ⟨fun _ _ h => matrix1_injective (congrArg Subtype.val h), matrix1Hom.rangeRestrict_surjective⟩
noncomputable def matrix2Equiv : G2 k ≃* matrixSubgroup2 (k:=k) :=
  MulEquiv.ofBijective matrix2Hom.rangeRestrict
    ⟨fun _ _ h => matrix2_injective (congrArg Subtype.val h), matrix2Hom.rangeRestrict_surjective⟩

theorem matrixSubgroup1_exact (m : Matrix.GeneralLinearGroup (Fin 2) k) :
    m ∈ matrixSubgroup1 ↔ ∃ (a : kˣ) (b : k), (m : Matrix (Fin 2) (Fin 2) k) =
      !![(a:k),b;0,(a:k)^2] := by
  constructor
  · rintro ⟨g,rfl⟩; exact ⟨g.a,b1 g,rfl⟩
  · rintro ⟨a,b,h⟩
    refine ⟨mk1 a b, Units.ext ?_⟩
    change matrix1 (mk1 a b) = _
    simpa [matrix1] using h.symm

theorem matrixSubgroup2_exact (m : Matrix.GeneralLinearGroup (Fin 3) k) :
    m ∈ matrixSubgroup2 ↔ ∃ (a : kˣ) (b c : k), (m : Matrix (Fin 3) (Fin 3) k) =
      !![(a:k),b,c;0,(a:k)^2,2*(a:k)*b;0,0,(a:k)^3] := by
  constructor
  · rintro ⟨g,rfl⟩; exact ⟨g.a,b2 g,c2 g,rfl⟩
  · rintro ⟨a,b,c,h⟩
    refine ⟨mk2 a b c, Units.ext ?_⟩
    change matrix2 (mk2 a b c) = _
    simpa [matrix2] using h.symm

end MaoLu41
