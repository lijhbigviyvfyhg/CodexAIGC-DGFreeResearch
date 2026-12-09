import MaoLuFreeDiagonal.RawContraction

namespace MaoLuFreeDiagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt
open scoped TensorProduct
noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 250000

theorem tensorUnderlying_wordTensor (D : DGData R) (u v : List (Fin 3)) (q : ℤ)
    (h : (u.length:ℤ)+(v.length:ℤ)=q) :
    tensorUnderlying D q (wordTensor D u v q h)=word R u ⊗ₜ[R] word R v :=
  tensorUnderlying_tmul D _ _ q h _ _

def rawDegreeProjection (D : DGData R) (q : ℤ) : RawTensor R →ₗ[R] RawTensor R :=
  (tensorUnderlying D q).comp (nativeTensorLift D q)

theorem rawDegreeProjection_word (D : DGData R) (u v : List (Fin 3)) (q : ℤ) :
    rawDegreeProjection D q (word R u ⊗ₜ[R] word R v)=
      if (u.length:ℤ)+(v.length:ℤ)=q then word R u ⊗ₜ[R] word R v else 0 := by
  change tensorUnderlying D q (nativeTensorLift D q (word R u ⊗ₜ[R] word R v))=_
  by_cases h : (u.length:ℤ)+(v.length:ℤ)=q
  · rw [nativeTensorLift_word D u v q h,tensorUnderlying_wordTensor,if_pos h]
  · simp only [nativeTensorLift,TensorProduct.lift.tmul,wordLinear_word,dif_neg h,if_neg h,map_zero]

theorem rawDegreeProjection_underlying (D : DGData R) (q : ℤ)
    (x : (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q) :
    rawDegreeProjection D q (tensorUnderlying D q x)=tensorUnderlying D q x := by
  exact congrArg (tensorUnderlying D q) (LinearMap.congr_fun (nativeTensorLift_underlying D q) x)

theorem rawBoundaryTerm_projection (D : DGData R) (i : Fin 3) (p : ℤ) (x : RawTensor R) :
    rawBoundaryTerm i (rawDegreeProjection D p x)=
      rawDegreeProjection D (p+1) (rawBoundaryTerm i x) := by
  have he : (rawBoundaryTerm (R:=R) i).comp (rawDegreeProjection D p)=
      (rawDegreeProjection D (p+1)).comp (rawBoundaryTerm i) := by
    apply raw_tensor_word_ext
    intro u v
    change rawBoundaryTerm i (rawDegreeProjection D p (word R u ⊗ₜ[R] word R v))=
      rawDegreeProjection D (p+1) (rawBoundaryTerm i (word R u ⊗ₜ[R] word R v))
    have hr : gen R i*word R v=word R (i::v) := rfl
    rw [rawBoundaryTerm_tmul,← word_snoc,hr,map_sub]
    by_cases h : (u.length:ℤ)+(v.length:ℤ)=p
    · have h₁ : (((u++[i]).length:ℕ):ℤ)+(v.length:ℤ)=p+1 := by
        simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
        omega
      have h₂ : (u.length:ℤ)+((i::v).length:ℤ)=p+1 := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; omega
      simp only [rawDegreeProjection_word,if_pos h,if_pos h₁,if_pos h₂]
      rw [rawBoundaryTerm_tmul,← word_snoc,hr]
    · have h₁ : (((u++[i]).length:ℕ):ℤ)+(v.length:ℤ)≠p+1 := by
        simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
        omega
      have h₂ : (u.length:ℤ)+((i::v).length:ℤ)≠p+1 := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; omega
      simp only [rawDegreeProjection_word,if_neg h,if_neg h₁,if_neg h₂,map_zero,sub_self]
  exact LinearMap.congr_fun he x

theorem rawBoundary_projection (D : DGData R) (p : ℤ) (v : Fin 3 → RawTensor R) :
    rawBoundary (fun i => rawDegreeProjection D p (v i))=
      rawDegreeProjection D (p+1) (rawBoundary v) := by
  change (∑ i : Fin 3, rawBoundaryTerm i (rawDegreeProjection D p (v i)))=
    rawDegreeProjection D (p+1) (∑ i : Fin 3, rawBoundaryTerm i (v i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact rawBoundaryTerm_projection D i p (v i)

/-- The canonical cut coefficients of a homogeneous multiplication-kernel element retain their grade. -/
theorem rawCut_homogeneous_kernel (D : DGData R) (q : ℤ)
    (x : (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q)
    (h : rawMultiply (tensorUnderlying D q x)=0) :
    (fun i : Fin 3 => rawDegreeProjection D (q-1) (rawCut (tensorUnderlying D q x) i))=
      rawCut (tensorUnderlying D q x) := by
  apply rawBoundary_injective
  rw [rawBoundary_projection,rawBoundary_rawCut,h,TensorProduct.tmul_zero,sub_zero]
  have he : q-1+1=q := by omega
  rw [he,rawDegreeProjection_underlying]

end
end MaoLuFreeDiagonal
