import MaoLuFreeDiagonal.RawBoundary

namespace MaoLuFreeDiagonal
open MaoLuDG MaoLuResolution
open scoped TensorProduct
noncomputable section
variable {R : Type} [CommRing R]

def rawWordCut : List (Fin 3) → A R →ₗ[R] (Fin 3 → RawTensor R)
  | [] => 0
  | i::w =>
      (rawCell i).comp ((TensorProduct.mk R (A R) (A R) 1).comp (rawLeftMul (word R w)))+
        (rawLeftVector (gen R i)).comp (rawWordCut w)

@[simp] theorem rawWordCut_nil (v : A R) : rawWordCut ([] : List (Fin 3)) v=0 := rfl

theorem rawWordCut_cons (i : Fin 3) (w : List (Fin 3)) (v : A R) :
    rawWordCut (i::w) v=rawCell i (1 ⊗ₜ[R] (word R w*v))+
      rawLeftVector (gen R i) (rawWordCut w v) := rfl

def rawCut : RawTensor R →ₗ[R] (Fin 3 → RawTensor R) :=
  TensorProduct.lift (wordLinear (R:=R) (fun w : List (Fin 3) => rawWordCut w))

theorem rawCut_word (w : List (Fin 3)) (v : A R) : rawCut (word R w ⊗ₜ[R] v)=rawWordCut w v := by
  simp only [rawCut,TensorProduct.lift.tmul,wordLinear_word]

theorem word_snoc (w : List (Fin 3)) (i : Fin 3) : word R (w++[i])=word R w*gen R i := by
  simp [word,gen,List.map_append,List.prod_append]

theorem rawWordCut_snoc (w : List (Fin 3)) (i : Fin 3) (v : A R) :
    rawWordCut (w++[i]) v=rawWordCut w (gen R i*v)+rawCell i (word R w ⊗ₜ[R] v) := by
  induction w with
  | nil => simp [rawWordCut,rawLeftMul,rawCell]
  | cons j w ih =>
    rw [List.cons_append,rawWordCut_cons,ih,rawWordCut_cons,map_add,rawLeftVector_cell]
    rw [word_snoc,word_cons,rawLeftTensor_tmul]
    simp only [gen,mul_assoc]
    exact (add_assoc _ _ _).symm

theorem rawBoundary_rawWordCut (w : List (Fin 3)) (v : A R) :
    rawBoundary (rawWordCut w v)=word R w ⊗ₜ[R] v-1 ⊗ₜ[R] (word R w*v) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [rawWordCut_cons,map_add,rawBoundary_cell,rawBoundaryTerm_tmul,rawBoundary_left,ih,map_sub,
      rawLeftTensor_tmul,rawLeftTensor_tmul]
    simp only [one_mul,mul_one,word_cons,gen,mul_assoc]
    abel

end
end MaoLuFreeDiagonal
