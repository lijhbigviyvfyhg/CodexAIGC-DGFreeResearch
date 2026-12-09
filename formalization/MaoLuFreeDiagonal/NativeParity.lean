import MaoLuFreeDiagonal.NativeBoundary

namespace MaoLuFreeDiagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt
open scoped TensorProduct
noncomputable section
variable {R : Type} [CommRing R]

theorem linear_map_units {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (s : ℤˣ) (x : M) : f (s • x)=s • f x := by simp [Units.smul_def]

def rawSignLeft : RawTensor R →ₗ[R] RawTensor R :=
  TensorProduct.map (signMap R).toLinearMap LinearMap.id

@[simp] theorem rawSignLeft_tmul (u v : A R) : rawSignLeft (u ⊗ₜ[R] v)=signMap R u ⊗ₜ[R] v := by
  simp [rawSignLeft]

theorem rawSignLeft_twice (x : RawTensor R) : rawSignLeft (rawSignLeft x)=x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp
  | add x y hx hy => simp only [map_add,hx,hy]

def nativeParity (D : DGData R) (q : ℤ) :
    (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q →ₗ[R]
      (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q :=
  (nativeTensorLift D q).comp (rawSignLeft.comp (tensorUnderlying D q))

theorem nativeParity_tmul (D : DGData R) (i j q : ℤ) (h : i+j=q)
    (a : zAlgPiece R i) (b : zAlgPiece R j) :
    nativeParity D q (tmul (dgAlgebra D).X (dgAlgebra D).X i j q h a b)=
      i.negOnePow • tmul (dgAlgebra D).X (dgAlgebra D).X i j q h a b := by
  change nativeTensorLift D q (rawSignLeft (tensorUnderlying D q
    (tmul (dgAlgebra D).X (dgAlgebra D).X i j q h a b)))=_
  rw [tensorUnderlying_tmul,rawSignLeft_tmul,sign_zDegree a.property,
    ← TensorProduct.smul_tmul',linear_map_units,nativeTensorLift_homogeneous]

theorem nativeParity_underlying (D : DGData R) (q : ℤ)
    (x : (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q) :
    tensorUnderlying D q (nativeParity D q x)=rawSignLeft (tensorUnderlying D q x) := by
  have he : (tensorUnderlying D q).comp (nativeParity D q)=rawSignLeft.comp (tensorUnderlying D q) := by
    apply tensor_component_ext (K:=(dgAlgebra D).X) (L:=(dgAlgebra D).X)
    intro i j h a b
    change tensorUnderlying D q (nativeParity D q (tmul (dgAlgebra D).X (dgAlgebra D).X i j q h a b))=_
    rw [nativeParity_tmul,linear_map_units,tensorUnderlying_tmul]
    change _=rawSignLeft (tensorUnderlying D q (tmul (dgAlgebra D).X (dgAlgebra D).X i j q h a b))
    rw [tensorUnderlying_tmul,rawSignLeft_tmul,sign_zDegree a.property,← TensorProduct.smul_tmul']
  exact LinearMap.congr_fun he x

theorem nativeParity_twice (D : DGData R) (q : ℤ)
    (x : (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q) : nativeParity D q (nativeParity D q x)=x := by
  apply tensorUnderlying_injective D q
  rw [nativeParity_underlying,nativeParity_underlying,rawSignLeft_twice]

def nativeParityCoefficients (D : DGData R) (p : ℤ) :
    (Fin 3 → (enveloping (dgAlgebra D) (dgAlgebra D)).X.X p) →ₗ[R]
      (Fin 3 → (enveloping (dgAlgebra D) (dgAlgebra D)).X.X p) where
  toFun v i := nativeParity D p (v i)
  map_add' v w := by funext i; exact map_add _ _ _
  map_smul' r v := by funext i; exact (nativeParity D p).map_smul r (v i)

theorem nativeParityCoefficients_twice (D : DGData R) (p : ℤ)
    (v : Fin 3 → (enveloping (dgAlgebra D) (dgAlgebra D)).X.X p) :
    nativeParityCoefficients D p (nativeParityCoefficients D p v)=v := by
  funext i
  exact nativeParity_twice D p (v i)

def nativeSignedBoundary (D : DGData R) (p q : ℤ) (h : p+1=q) :=
  (nativeBoundary D p q h).comp (nativeParityCoefficients D p)

theorem nativeSignedBoundary_injective (D : DGData R) (p q : ℤ) (h : p+1=q) :
    Function.Injective (nativeSignedBoundary D p q h) := by
  intro v w he
  have hp := nativeBoundary_injective D p q h he
  have hx := congrArg (nativeParityCoefficients D p) hp
  rw [nativeParityCoefficients_twice,nativeParityCoefficients_twice] at hx
  exact hx

theorem native_signed_boundary_exact (D : DGData R) (q : ℤ)
    (x : (enveloping (dgAlgebra D) (dgAlgebra D)).X.X q) :
    (multiplication (dgAlgebra D)).f q x=0 ↔
      ∃ v : Fin 3 → (enveloping (dgAlgebra D) (dgAlgebra D)).X.X (q-1),
        nativeSignedBoundary D (q-1) q (by omega) v=x := by
  rw [native_boundary_exact]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨nativeParityCoefficients D (q-1) v,?_⟩
    change nativeBoundary D (q-1) q (by omega) (nativeParityCoefficients D (q-1)
      (nativeParityCoefficients D (q-1) v))=x
    rw [nativeParityCoefficients_twice,hv]
  · rintro ⟨v,hv⟩
    exact ⟨nativeParityCoefficients D (q-1) v,hv⟩

end
end MaoLuFreeDiagonal
