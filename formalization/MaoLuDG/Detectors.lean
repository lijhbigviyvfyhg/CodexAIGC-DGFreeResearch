import MaoLuDG.CyclePowers
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Polynomial.Coeff

namespace MaoLuDG
open Polynomial Matrix
noncomputable section
variable {R : Type} [CommRing R]

abbrev DetectMatrix (R : Type) [CommRing R] := Matrix (Fin 2) (Fin 2) (Polynomial R)

def detectZ (R : Type) [CommRing R] : DetectMatrix R := !![0,1;0,0]
def detectA1 (R : Type) [CommRing R] : DetectMatrix R := !![0,0;X,0]
def detectA2 (R : Type) [CommRing R] : DetectMatrix R := !![X,0;0,-X]

def detector1 (R : Type) [CommRing R] : PaperAlgebra R →ₐ[R] DetectMatrix R :=
  FreeAlgebra.lift R (fun i => if i=0 then detectA1 R else if i=1 then 0 else detectZ R)
def detector2 (R : Type) [CommRing R] : PaperAlgebra R →ₐ[R] DetectMatrix R :=
  FreeAlgebra.lift R (fun i => if i=0 then detectA2 R else if i=1 then 0 else detectZ R)

@[simp] theorem detector1_gen0 : detector1 R (gen R 0)=detectA1 R := by simp [detector1,gen]
@[simp] theorem detector1_gen1 : detector1 R (gen R 1)=0 := by simp [detector1,gen]
@[simp] theorem detector1_gen2 : detector1 R (gen R 2)=detectZ R := by simp [detector1,gen]
@[simp] theorem detector2_gen0 : detector2 R (gen R 0)=detectA2 R := by simp [detector2,gen]
@[simp] theorem detector2_gen1 : detector2 R (gen R 1)=0 := by simp [detector2,gen]
@[simp] theorem detector2_gen2 : detector2 R (gen R 2)=detectZ R := by simp [detector2,gen]

theorem detector1_dgen (i : Fin 3) : detector1 R (d1 R (gen R i))=0 := by
  fin_cases i
  · change detector1 R (d1 R (gen R 0))=0
    rw [d1_gen0,map_mul,detector1_gen2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [detectZ,Matrix.mul_apply,Fin.sum_univ_two]
  · change detector1 R (d1 R (gen R 1))=0
    simp
  · change detector1 R (d1 R (gen R 2))=0
    simp

theorem detector2_dgen (i : Fin 3) : detector2 R (d2 R (gen R i))=0 := by
  fin_cases i
  · change detector2 R (d2 R (gen R 0))=0
    rw [d2_gen0,map_mul,detector2_gen2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [detectZ,Matrix.mul_apply,Fin.sum_univ_two]
  · change detector2 R (d2 R (gen R 1))=0
    rw [d2_gen1,map_add,map_mul,map_mul,detector2_gen0,detector2_gen2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [detectA2,detectZ,Matrix.mul_apply,Fin.sum_univ_two]
  · change detector2 R (d2 R (gen R 2))=0
    simp

@[simp] theorem detector1_d (x : PaperAlgebra R) : detector1 R (d1 R x)=0 := by
  have h : (detector1 R).toLinearMap.comp (d1 R) = 0 := by
    apply linear_word_ext
    intro w
    change detector1 R (d1 R (word R w))=0
    induction w with
    | nil => simp
    | cons a w ih =>
      change detector1 R (d1 R (gen R a*word R w))=0
      simp only [d1_gen_mul,map_sub,map_mul,detector1_dgen,ih,zero_mul,mul_zero,sub_self]
  exact DFunLike.congr_fun h x

@[simp] theorem detector2_d (x : PaperAlgebra R) : detector2 R (d2 R x)=0 := by
  have h : (detector2 R).toLinearMap.comp (d2 R) = 0 := by
    apply linear_word_ext
    intro w
    change detector2 R (d2 R (word R w))=0
    induction w with
    | nil => simp
    | cons a w ih =>
      change detector2 R (d2 R (gen R a*word R w))=0
      simp only [d2_gen_mul,map_sub,map_mul,detector2_dgen,ih,zero_mul,mul_zero,sub_self]
  exact DFunLike.congr_fun h x

@[simp] theorem detector1_cycle : detector1 R (cycle1 R) =
    algebraMap (Polynomial R) (DetectMatrix R) X := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cycle1,detectA1,detectZ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.algebraMap_eq_diagonal]

@[simp] theorem detector2_cycle : detector2 R (cycle2 R) =
    algebraMap (Polynomial R) (DetectMatrix R) (X^2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cycle2,detectA2,detectZ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.algebraMap_eq_diagonal,pow_two]

theorem detector1_odd_entry (m : ℕ) :
    detector1 R (gen R 2*cycle1 R^m) 0 1 = (X:Polynomial R)^m := by
  rw [map_mul,map_pow,detector1_gen2,detector1_cycle,← map_pow]
  simp [detectZ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.algebraMap_eq_diagonal]

theorem detector2_odd_entry (m : ℕ) :
    detector2 R (gen R 2*cycle2 R^m) 0 1 = (X:Polynomial R)^(2*m) := by
  rw [map_mul,map_pow,detector2_gen2,detector2_cycle,← map_pow]
  simp [detectZ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.algebraMap_eq_diagonal,← pow_mul]

theorem cycle1_odd_scalar_boundary {m : ℕ} {r : R} {v : PaperAlgebra R}
    (h : d1 R v = r • (gen R 2*cycle1 R^m)) : r=0 := by
  have e := congrArg (fun x => detector1 R x 0 1) h
  dsimp only at e
  rw [detector1_d] at e
  simp only [map_smul,Matrix.smul_apply,detector1_odd_entry] at e
  have ec := congrArg (fun p : Polynomial R => p.coeff m) e
  simpa using ec.symm

theorem cycle2_odd_scalar_boundary {m : ℕ} {r : R} {v : PaperAlgebra R}
    (h : d2 R v = r • (gen R 2*cycle2 R^m)) : r=0 := by
  have e := congrArg (fun x => detector2 R x 0 1) h
  dsimp only at e
  rw [detector2_d] at e
  simp only [map_smul,Matrix.smul_apply,detector2_odd_entry] at e
  have ec := congrArg (fun p : Polynomial R => p.coeff (2*m)) e
  simpa using ec.symm

end
end MaoLuDG
