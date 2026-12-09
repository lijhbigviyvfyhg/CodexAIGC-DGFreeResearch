import MaoLuFreeDiagonal.RhoBoundary

namespace MaoLuFreeDiagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt
open scoped TensorProduct
noncomputable section
variable {R : Type} [CommRing R]

def nativeLiftCoefficients (D : DGData R) (p : ℤ) : (Fin 3 → RawTensor R) →ₗ[R]
    (Fin 3 → (enveloping (dgAlgebra D) (dgAlgebra D)).X.X p) where
  toFun v i := nativeTensorLift D p (v i)
  map_add' v w := by funext i; exact map_add _ _ _
  map_smul' r v := by funext i; exact (nativeTensorLift D p).map_smul r (v i)

def nativeCut (D : DGData R) (q p : ℤ) (_h : q-1=p) :
    (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q →ₗ[R]
      (Fin 3 → (enveloping (dgAlgebra D) (dgAlgebra D)).X.X p) :=
  (nativeParityCoefficients D p).comp ((nativeLiftCoefficients D p).comp (rawCut.comp (tensorUnderlying D q)))

theorem nativeCut_boundary (D : DGData R) (p q : ℤ) (h : p+1=q) (hp : q-1=p)
    (x : (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q)
    (hx : (multiplication (dgAlgebra D)).f q x=0) :
    nativeSignedBoundary D p q h (nativeCut D q p hp x)=x := by
  obtain rfl : p=q-1 := hp.symm
  have hm : rawMultiply (tensorUnderlying D q x)=0 := by rw [rawMultiply_tensorUnderlying,hx]; rfl
  apply tensorUnderlying_injective D q
  change tensorUnderlying D q
    (nativeBoundary D (q-1) q h (nativeParityCoefficients D (q-1)
      (nativeParityCoefficients D (q-1) (nativeLiftCoefficients D (q-1) (rawCut (tensorUnderlying D q x))))))=_
  rw [nativeParityCoefficients_twice,nativeBoundary_underlying]
  change rawBoundary (fun i => rawDegreeProjection D (q-1) (rawCut (tensorUnderlying D q x) i))=_
  rw [rawCut_homogeneous_kernel D q x hm,rawBoundary_rawCut,hm,TensorProduct.tmul_zero,sub_zero]

end
end MaoLuFreeDiagonal
