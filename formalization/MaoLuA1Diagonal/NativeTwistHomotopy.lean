import MaoLuA1Diagonal.RawDifferential

namespace MaoLuA1Diagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuFreeDiagonal
open scoped TensorProduct
open CochainComplex.HomComplex
noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 300000

def qDifferential (p q : ℤ) : (E1 R).X.X p →ₗ[R] (E1 R).X.X q := ((Q1 R).X.d p q).hom

def nativeTwistHomotopy (q p : ℤ) (_h : q-1=p) : (E1 R).X.X q →ₗ[R] (E1 R).X.X p :=
  (nativeTensorLift (data1 R) p).comp (rawTwistHomotopy.comp (tensorUnderlying (data1 R) q))

theorem nativeTwistHomotopy_underlying (q p : ℤ) (h : q-1=p) (x : (E1 R).X.X q) :
    tensorUnderlying (data1 R) p (nativeTwistHomotopy q p h x)=
      rawTwistHomotopy (tensorUnderlying (data1 R) q x) := by
  have he : (tensorUnderlying (data1 R) p).comp (nativeTwistHomotopy q p h)=
      rawTwistHomotopy.comp (tensorUnderlying (data1 R) q) := by
    apply tensor_component_ext (K:=(A1 R).X) (L:=(A1 R).X)
    intro i j hij a b
    change tensorUnderlying (data1 R) p (nativeTensorLift (data1 R) p
      (rawTwistHomotopy (tensorUnderlying (data1 R) q (tmul (A1 R).X (A1 R).X i j q hij a b))))=
      rawTwistHomotopy (tensorUnderlying (data1 R) q (tmul (A1 R).X (A1 R).X i j q hij a b))
    rw [tensorUnderlying_tmul,rawTwistHomotopy_tmul,sign_zDegree a.property,
      TensorProduct.tmul_neg,← TensorProduct.smul_tmul',map_neg,linear_map_units,
      map_neg,linear_map_units]
    have hh : i+(j-1)=p := by omega
    have hl := nativeTensorLift_homogeneous (data1 R) i (j-1) p hh a (homogeneousHead 1 j b)
    change nativeTensorLift (data1 R) p (a.val ⊗ₜ[R] head 1 b.val)=_ at hl
    rw [hl,tensorUnderlying_tmul]
    rfl
  exact LinearMap.congr_fun he x

theorem native_twist_contraction (q : ℤ) (x : (E1 R).X.X q) :
    qDifferential (q-1) q (nativeTwistHomotopy q (q-1) rfl x)+
      nativeTwistHomotopy (q+1) q (by omega) (qDifferential q (q+1) x)=x := by
  apply tensorUnderlying_injective (data1 R) q
  rw [map_add]
  change tensorUnderlying (data1 R) q ((Q1 R).X.d (q-1) q (nativeTwistHomotopy q (q-1) rfl x))+
    tensorUnderlying (data1 R) q (nativeTwistHomotopy (q+1) q (by omega) ((Q1 R).X.d q (q+1) x))=_
  rw [nativeTwistDifferential_underlying (q-1) q (by omega),
    nativeTwistHomotopy_underlying,nativeTwistHomotopy_underlying,
    nativeTwistDifferential_underlying q (q+1) rfl]
  exact raw_twist_contraction _

def q1HomotopyCochain (R : Type) [CommRing R] : Cochain (Q1 R).X (Q1 R).X (-1) :=
  Cochain.mk fun q p h => ModuleCat.ofHom (nativeTwistHomotopy q p (by omega))

theorem q1_delta_homotopy (R : Type) [CommRing R] :
    δ (-1) 0 (q1HomotopyCochain R)=Cochain.ofHom (𝟙 (Q1 R).X) := by
  apply Cochain.ext
  intro p q h
  obtain rfl : q=p := by omega
  rw [δ_v (-1) 0 (by omega) _ q q (add_zero q) (q-1) (q+1) (by omega) rfl]
  simp only [Int.negOnePow_zero,one_smul]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change qDifferential (q-1) q (nativeTwistHomotopy q (q-1) rfl x)+
    nativeTwistHomotopy (q+1) q (by omega) (qDifferential q (q+1) x)=x
  exact native_twist_contraction q x

def q1Contraction (R : Type) [CommRing R] : Homotopy (𝟙 (Q1 R).X) 0 :=
  (Cochain.equivHomotopy _ _).symm ⟨q1HomotopyCochain R,by
    rw [q1_delta_homotopy]
    simp only [Cochain.ofHom_zero,add_zero]⟩

end
end MaoLuA1Diagonal
