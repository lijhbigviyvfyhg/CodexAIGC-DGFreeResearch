import MaoLuFreeDiagonal.RawDegreeProjection

namespace MaoLuFreeDiagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt
open scoped TensorProduct
noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 250000

def nativeCoefficientUnderlying (D : DGData R) (p : ℤ) :
    (Fin 3 → (enveloping (dgAlgebra D) (dgAlgebra D)).X.X p) →ₗ[R] (Fin 3 → RawTensor R) where
  toFun v i := tensorUnderlying D p (v i)
  map_add' v w := by funext i; exact map_add _ _ _
  map_smul' r v := by funext i; exact (tensorUnderlying D p).map_smul r (v i)

/-- The genuine graded adjacent-cut boundary on the standard total tensor components. -/
def nativeBoundary (D : DGData R) (p q : ℤ) (_h : p+1=q) :
    (Fin 3 → (enveloping (dgAlgebra D) (dgAlgebra D)).X.X p) →ₗ[R]
      (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q :=
  (nativeTensorLift D q).comp (rawBoundary.comp (nativeCoefficientUnderlying D p))

theorem nativeBoundary_underlying (D : DGData R) (p q : ℤ) (h : p+1=q)
    (v : Fin 3 → (enveloping (dgAlgebra D) (dgAlgebra D)).X.X p) :
    tensorUnderlying D q (nativeBoundary D p q h v)=
      rawBoundary (fun i => tensorUnderlying D p (v i)) := by
  obtain rfl : q=p+1 := h.symm
  change rawDegreeProjection D (p+1) (rawBoundary (fun i => tensorUnderlying D p (v i)))=_
  have he := (rawBoundary_projection D p (fun i => tensorUnderlying D p (v i))).symm
  simpa only [rawDegreeProjection_underlying] using he

theorem nativeBoundary_injective (D : DGData R) (p q : ℤ) (h : p+1=q) :
    Function.Injective (nativeBoundary D p q h) := by
  intro v w he
  have hx := congrArg (tensorUnderlying D q) he
  rw [nativeBoundary_underlying,nativeBoundary_underlying] at hx
  have hc := rawBoundary_injective hx
  funext i
  exact tensorUnderlying_injective D p (congrFun hc i)

theorem rawMultiply_tensorUnderlying (D : DGData R) (q : ℤ)
    (x : (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q) :
    rawMultiply (tensorUnderlying D q x)=((multiplication (dgAlgebra D)).f q x).val := by
  have he : (rawMultiply (R:=R)).comp (tensorUnderlying D q)=
      (zAlgPiece R q).subtype.comp ((multiplication (dgAlgebra D)).f q).hom := by
    apply tensor_component_ext (K:=(dgAlgebra D).X) (L:=(dgAlgebra D).X)
    intro i j h a b
    change rawMultiply (tensorUnderlying D q (tmul (dgAlgebra D).X (dgAlgebra D).X i j q h a b))=_
    rw [tensorUnderlying_tmul,rawMultiply_tmul]
    change a.val*b.val=(actionComponent (regularModule (dgAlgebra D)) i j q h (a ⊗ₜ[R] b)).val
    rw [MaoLuExt.algebra_actionComponent]
    rfl
  exact LinearMap.congr_fun he x

theorem nativeBoundary_multiply_zero (D : DGData R) (p q : ℤ) (h : p+1=q)
    (v : Fin 3 → (enveloping (dgAlgebra D) (dgAlgebra D)).X.X p) :
    (multiplication (dgAlgebra D)).f q (nativeBoundary D p q h v)=0 := by
  apply Subtype.ext
  have he := (rawMultiply_tensorUnderlying D q (nativeBoundary D p q h v)).symm
  rw [nativeBoundary_underlying,rawMultiply_boundary] at he
  exact he

/-- Exactness of the free-algebra multiplication kernel, with the actual grading retained. -/
theorem native_boundary_exact (D : DGData R) (q : ℤ)
    (x : (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q) :
    (multiplication (dgAlgebra D)).f q x=0 ↔
      ∃ v : Fin 3 → (enveloping (dgAlgebra D) (dgAlgebra D)).X.X (q-1),
        nativeBoundary D (q-1) q (by omega) v=x := by
  constructor
  · intro h
    have hm : rawMultiply (tensorUnderlying D q x)=0 := by
      rw [rawMultiply_tensorUnderlying,h]
      rfl
    refine ⟨fun i => nativeTensorLift D (q-1) (rawCut (tensorUnderlying D q x) i),?_⟩
    apply tensorUnderlying_injective D q
    rw [nativeBoundary_underlying]
    change rawBoundary (fun i => rawDegreeProjection D (q-1) (rawCut (tensorUnderlying D q x) i))=
      tensorUnderlying D q x
    rw [rawCut_homogeneous_kernel D q x hm,rawBoundary_rawCut,hm,TensorProduct.tmul_zero,sub_zero]
  · rintro ⟨v,rfl⟩
    exact nativeBoundary_multiply_zero D (q-1) q (by omega) v

end
end MaoLuFreeDiagonal
