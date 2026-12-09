import MaoLuMinimalization.ElementaryHomotopy
import MaoLuMinimalization.SplitProjection

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S]
variable (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
  (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))
  (p : ℤ) (ip : Fin (rank p)) (iq : Fin (rank (p+1))) (u : Sˣ)

def pivotBackward : K.X (p+1)⟶K.X p :=
  ModuleCat.ofHom ((basisCoordinate (b (p+1)) iq).smulRight ((↑(u⁻¹):S) • b p ip))

@[simp] theorem pivotBackward_apply (x : K.X (p+1)) :
    pivotBackward K rank b p ip iq u x=basisCoordinate (b (p+1)) iq x • ((↑(u⁻¹):S) • b p ip) := rfl

def pivotLowFunctional : K.X p→ₗ[S]S :=
  (↑(u⁻¹):S) • (basisCoordinate (b (p+1)) iq).comp (K.d p (p+1)).hom

theorem pivotLowFunctional_basis
    (hu : basisCoordinate (b (p+1)) iq (K.d p (p+1) (b p ip))=(u:S)) :
    pivotLowFunctional K rank b p iq u (b p ip)=1 := by
  change (↑(u⁻¹):S) * basisCoordinate (b (p+1)) iq (K.d p (p+1) (b p ip))=1
  rw [hu,Units.inv_mul]

theorem pivotBackward_partialInverse
    (hu : basisCoordinate (b (p+1)) iq (K.d p (p+1) (b p ip))=(u:S)) :
    pivotBackward K rank b p ip iq u ≫ K.d p (p+1) ≫ pivotBackward K rank b p ip iq u=
      pivotBackward K rank b p ip iq u := by
  apply ModuleCat.hom_ext
  exact splitBackward_partialInverse (K.d p (p+1)).hom (basisCoordinate (b (p+1)) iq)
    ((↑(u⁻¹):S) • b p ip) (by simp only [map_smul,hu,smul_eq_mul,Units.inv_mul])

def pivotCancellation
    (hu : basisCoordinate (b (p+1)) iq (K.d p (p+1) (b p ip))=(u:S)) :
    HomotopyEquiv K (imageComplex K (elementaryProjection K p (pivotBackward K rank b p ip iq u))) :=
  elementaryCancellation K p _ (pivotBackward_partialInverse K rank b p ip iq u hu)

end
end MaoLuMinimalization
