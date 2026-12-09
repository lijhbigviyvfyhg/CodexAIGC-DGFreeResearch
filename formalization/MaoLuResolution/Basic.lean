import MaoLuDG.Cohomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologicalComplex

namespace MaoLuResolution
open MaoLuDG
set_option linter.unusedSimpArgs false
noncomputable section
variable {R : Type} [CommRing R]

abbrev A (R : Type) [CommRing R] := PaperAlgebra R
abbrev F (R : Type) [CommRing R] (n : ℕ) := Fin n → A R

def augmentation (R : Type) [CommRing R] : A R →ₐ[R] R := FreeAlgebra.lift R (fun _ => 0)

@[simp] theorem augmentation_gen (i : Fin 3) : augmentation R (gen R i)=0 := by
  simp [augmentation,gen]

theorem augmentation_eq_coeff (x : A R) : augmentation R x=wordCoeff [] x := by
  have h : (augmentation R).toLinearMap=wordCoeff [] := by
    apply linear_word_ext
    intro w
    cases w with
    | nil => simp
    | cons i w =>
      simp only [word_cons,map_mul,show FreeAlgebra.ι R i=gen R i from rfl,augmentation_gen,zero_mul]
      simpa [word] using (wordCoeff_word (R:=R) [] (i::w)).symm
  exact DFunLike.congr_fun h x

@[simp] theorem augmentation_d (D : DGData R) (x : A R) : augmentation R (D.d x)=0 := by
  have h : (augmentation R).toLinearMap.comp D.d=0 := by
    apply linear_word_ext
    intro w
    change augmentation R (D.d (word R w))=0
    rw [augmentation_eq_coeff]
    exact wordCoeff_inDegree_eq_zero (D.degree (inDegree_word w)) [] (by simp)
  exact DFunLike.congr_fun h x

theorem sign_even {m : ℕ} {x : A R} (hx : InDegree (2*m) x) : signMap R x=x := by
  rw [signMap_inDegree hx]
  simp [pow_mul]

theorem sign_odd {m : ℕ} {x : A R} (hx : InDegree (2*m+1) x) : signMap R x=-x := by
  rw [signMap_inDegree hx]
  simp [pow_add,pow_mul]

theorem mul_even (D : DGData R) {m : ℕ} {x : A R} (hx : InDegree (2*m) x) (y : A R) :
    D.d (x*y)=D.d x*y+x*D.d y := by rw [D.leibniz,sign_even hx]

theorem mul_odd (D : DGData R) {m : ℕ} {x : A R} (hx : InDegree (2*m+1) x) (y : A R) :
    D.d (x*y)=D.d x*y-x*D.d y := by rw [D.leibniz,sign_odd hx,neg_mul,sub_eq_add_neg]

def VectorDegree {n : ℕ} (q : ℕ) (v : F R n) : Prop := ∀ i, InDegree q (v i)

def vectorPiece (R : Type) [CommRing R] (n q : ℕ) : Submodule R (F R n) where
  carrier := VectorDegree q
  zero_mem' := fun _ => inDegree_zero _
  add_mem' hx hy i := inDegree_add (hx i) (hy i)
  smul_mem' r _ hx i := inDegree_smul r (hx i)

def df1 (R : Type) [CommRing R] : F R 3 →ₗ[R] F R 3 where
  toFun v := ![d1 R (v 0)+signMap R (v 1)*gen R 2+signMap R (v 2)*gen R 0,
    d1 R (v 1)+signMap R (v 2)*gen R 2,d1 R (v 2)]
  map_add' v w := by funext i; fin_cases i <;> simp [map_add,add_mul] <;> abel
  map_smul' r v := by funext i; fin_cases i <;> simp [map_smul,smul_add,smul_mul_assoc]

def df2 (R : Type) [CommRing R] : F R 4 →ₗ[R] F R 4 where
  toFun v := ![d2 R (v 0)+signMap R (v 1)*gen R 2+signMap R (v 2)*gen R 0+signMap R (v 3)*gen R 1,
    d2 R (v 1)+signMap R (v 2)*gen R 2+signMap R (v 3)*gen R 0,
    d2 R (v 2)+signMap R (v 3)*gen R 2,d2 R (v 3)]
  map_add' v w := by funext i; fin_cases i <;> simp [map_add,add_mul] <;> abel
  map_smul' r v := by funext i; fin_cases i <;> simp [map_smul,smul_add,smul_mul_assoc]

theorem leibniz1 (x y : A R) : d1 R (x*y)=d1 R x*y+signMap R x*d1 R y := (data1 R).leibniz x y
theorem leibniz2 (x y : A R) : d2 R (x*y)=d2 R x*y+signMap R x*d2 R y := (data2 R).leibniz x y

@[simp] theorem df1_square (v : F R 3) : df1 R (df1 R v)=0 := by
  have h (x : A R) : d1 R (signMap R x) = -signMap R (d1 R x) := (data1 R).sign_anticommutes x
  funext i
  fin_cases i <;> simp [df1,map_add,leibniz1,h,d1_square_zero,signMap_gen,neg_mul,mul_neg,add_mul,mul_assoc,neg_one_smul] <;> abel

@[simp] theorem df2_square (v : F R 4) : df2 R (df2 R v)=0 := by
  have h (x : A R) : d2 R (signMap R x) = -signMap R (d2 R x) := (data2 R).sign_anticommutes x
  funext i
  fin_cases i <;> simp [df2,map_add,leibniz2,h,d2_square_zero,signMap_gen,neg_mul,mul_neg,mul_add,add_mul,mul_assoc,neg_one_smul] <;> abel

theorem df1_degree {q : ℕ} {v : F R 3} (hv : VectorDegree q v) : VectorDegree (q+1) (df1 R v) := by
  have hs (i : Fin 3) : InDegree q (signMap R (v i)) := by
    rw [signMap_inDegree (hv i)]; exact inDegree_smul _ (hv i)
  intro i
  fin_cases i
  · exact inDegree_add (inDegree_add (d1_degree (hv 0)) (inDegree_mul (hs 1) (inDegree_gen 2)))
      (inDegree_mul (hs 2) (inDegree_gen 0))
  · exact inDegree_add (d1_degree (hv 1)) (inDegree_mul (hs 2) (inDegree_gen 2))
  · exact d1_degree (hv 2)

theorem df2_degree {q : ℕ} {v : F R 4} (hv : VectorDegree q v) : VectorDegree (q+1) (df2 R v) := by
  have hs (i : Fin 4) : InDegree q (signMap R (v i)) := by
    rw [signMap_inDegree (hv i)]; exact inDegree_smul _ (hv i)
  intro i
  fin_cases i
  · exact inDegree_add (inDegree_add (inDegree_add (d2_degree (hv 0))
      (inDegree_mul (hs 1) (inDegree_gen 2))) (inDegree_mul (hs 2) (inDegree_gen 0)))
      (inDegree_mul (hs 3) (inDegree_gen 1))
  · exact inDegree_add (inDegree_add (d2_degree (hv 1)) (inDegree_mul (hs 2) (inDegree_gen 2)))
      (inDegree_mul (hs 3) (inDegree_gen 0))
  · exact inDegree_add (d2_degree (hv 2)) (inDegree_mul (hs 3) (inDegree_gen 2))
  · exact d2_degree (hv 3)

theorem df1_leibniz (a : A R) (v : F R 3) :
    df1 R (a • v) = d1 R a • v+signMap R a • df1 R v := by
  funext i
  fin_cases i <;> simp [df1,Pi.smul_apply,smul_eq_mul,leibniz1,map_mul,mul_add,mul_assoc] <;> abel

theorem df2_leibniz (a : A R) (v : F R 4) :
    df2 R (a • v) = d2 R a • v+signMap R a • df2 R v := by
  funext i
  fin_cases i <;> simp [df2,Pi.smul_apply,smul_eq_mul,leibniz2,map_mul,mul_add,mul_assoc] <;> abel

def augF {n : ℕ} (i : Fin n) : F R n →ₗ[R] R := (augmentation R).toLinearMap.comp (LinearMap.proj i)

@[simp] theorem augF_df1 (i : Fin 3) (v : F R 3) : augF i (df1 R v)=0 := by
  fin_cases i <;> simp [augF,df1,show d1 R=(data1 R).d from rfl]

@[simp] theorem augF_df2 (i : Fin 4) (v : F R 4) : augF i (df2 R v)=0 := by
  fin_cases i <;> simp [augF,df2,show d2 R=(data2 R).d from rfl]

end
end MaoLuResolution
