import MaoLuFreeDiagonal.TensorUnderlying

namespace MaoLuFreeDiagonal
open MaoLuDG MaoLuResolution
open scoped TensorProduct
noncomputable section
variable {R : Type} [CommRing R]

def rawLeftMul (a : A R) : A R →ₗ[R] A R where
  toFun b := a*b
  map_add' b c := mul_add a b c
  map_smul' r b := mul_smul_comm r a b

def rawRightMul (a : A R) : A R →ₗ[R] A R where
  toFun b := b*a
  map_add' b c := add_mul b c a
  map_smul' r b := smul_mul_assoc r b a

def rawLeftTensor (a : A R) : RawTensor R →ₗ[R] RawTensor R :=
  TensorProduct.map (rawLeftMul a) LinearMap.id

@[simp] theorem rawLeftTensor_tmul (a u v : A R) :
    rawLeftTensor a (u ⊗ₜ[R] v)=(a*u) ⊗ₜ[R] v := by
  simp [rawLeftTensor,rawLeftMul]

def rawLeftVector (a : A R) : (Fin 3 → RawTensor R) →ₗ[R] (Fin 3 → RawTensor R) where
  toFun v i := rawLeftTensor a (v i)
  map_add' v w := by funext i; exact map_add _ _ _
  map_smul' r v := by funext i; exact (rawLeftTensor a).map_smul r (v i)

def rawCell (i : Fin 3) : RawTensor R →ₗ[R] (Fin 3 → RawTensor R) :=
  LinearMap.single R (fun _ : Fin 3 => RawTensor R) i

theorem rawLeftVector_cell (a : A R) (i : Fin 3) (x : RawTensor R) :
    rawLeftVector a (rawCell i x)=rawCell i (rawLeftTensor a x) := by
  funext j
  change rawLeftTensor a ((Pi.single i x : Fin 3 → RawTensor R) j)=
    (Pi.single i (rawLeftTensor a x) : Fin 3 → RawTensor R) j
  by_cases hj : j=i
  · subst j; rw [Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,map_zero]

def rawBoundaryTerm (i : Fin 3) : RawTensor R →ₗ[R] RawTensor R :=
  TensorProduct.map (rawRightMul (gen R i)) LinearMap.id-
    TensorProduct.map LinearMap.id (rawLeftMul (gen R i))

@[simp] theorem rawBoundaryTerm_tmul (i : Fin 3) (u v : A R) :
    rawBoundaryTerm i (u ⊗ₜ[R] v)=(u*gen R i) ⊗ₜ[R] v-u ⊗ₜ[R] (gen R i*v) := by
  simp [rawBoundaryTerm,rawRightMul,rawLeftMul]

def rawBoundary : (Fin 3 → RawTensor R) →ₗ[R] RawTensor R where
  toFun v := ∑ i : Fin 3, rawBoundaryTerm i (v i)
  map_add' v w := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' r v := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

theorem rawBoundary_cell (i : Fin 3) (x : RawTensor R) : rawBoundary (rawCell i x)=rawBoundaryTerm i x := by
  change (∑ j : Fin 3, rawBoundaryTerm j ((Pi.single i x : Fin 3 → RawTensor R) j))=rawBoundaryTerm i x
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji,map_zero]
  · intro h
    exact (h (Finset.mem_univ i)).elim

theorem rawBoundaryTerm_left (a : A R) (i : Fin 3) (x : RawTensor R) :
    rawBoundaryTerm i (rawLeftTensor a x)=rawLeftTensor a (rawBoundaryTerm i x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [mul_assoc]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem rawBoundary_left (a : A R) (v : Fin 3 → RawTensor R) :
    rawBoundary (rawLeftVector a v)=rawLeftTensor a (rawBoundary v) := by
  change (∑ i : Fin 3, rawBoundaryTerm i (rawLeftTensor a (v i)))=
    rawLeftTensor a (∑ i : Fin 3, rawBoundaryTerm i (v i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact rawBoundaryTerm_left a i (v i)

theorem rawCells_sum (v : Fin 3 → RawTensor R) : (∑ i : Fin 3, rawCell i (v i))=v := by
  funext j
  change (∑ i : Fin 3, (Pi.single i (v i) : Fin 3 → RawTensor R)) j=v j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hij
    rw [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro h
    exact (h (Finset.mem_univ j)).elim

end
end MaoLuFreeDiagonal
