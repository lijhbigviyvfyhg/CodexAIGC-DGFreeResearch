import MaoLuMinimalization.Pivot
import MaoLuMinimalization.KernelBasis

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S]
variable (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
  (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))
  (p : ℤ) (ip : Fin (rank p)) (iq : Fin (rank (p+1))) (u : Sˣ)

def pivotProjection : K⟶K := elementaryProjection K p (pivotBackward K rank b p ip iq u)
def pivotRemainder : CochainComplex (ModuleCat.{0} S) ℤ := imageComplex K (pivotProjection K rank b p ip iq u)

theorem pivotProjection_low : ((pivotProjection K rank b p ip iq u).f p).hom=
    removeFunctional (pivotLowFunctional K rank b p iq u) (b p ip) := by
  apply LinearMap.ext
  intro x
  change x-(elementaryBoundary K p (pivotBackward K rank b p ip iq u)).f p x=
    x-pivotLowFunctional K rank b p iq u x • b p ip
  rw [elementaryBoundary_low]
  change x-basisCoordinate (b (p+1)) iq (K.d p (p+1) x) • ((↑(u⁻¹):S) • b p ip)=
    x-((↑(u⁻¹):S)*basisCoordinate (b (p+1)) iq (K.d p (p+1) x)) • b p ip
  rw [smul_smul,mul_comm (basisCoordinate (b (p+1)) iq (K.d p (p+1) x))]

theorem pivotProjection_high : ((pivotProjection K rank b p ip iq u).f (p+1)).hom=
    removeFunctional (basisCoordinate (b (p+1)) iq) ((↑(u⁻¹):S) • K.d p (p+1) (b p ip)) := by
  apply LinearMap.ext
  intro x
  change x-(elementaryBoundary K p (pivotBackward K rank b p ip iq u)).f (p+1) x=
    x-basisCoordinate (b (p+1)) iq x • ((↑(u⁻¹):S) • K.d p (p+1) (b p ip))
  rw [elementaryBoundary_high]
  change x-(K.d p (p+1)).hom (basisCoordinate (b (p+1)) iq x • ((↑(u⁻¹):S) • b p ip))=_
  rw [(K.d p (p+1)).hom.map_smul,(K.d p (p+1)).hom.map_smul]

theorem pivotProjection_off (i : ℤ) (hi : i≠p) (hi' : i≠p+1) :
    (pivotProjection K rank b p ip iq u).f i=𝟙 _ := by
  change (𝟙 K-elementaryBoundary K p (pivotBackward K rank b p ip iq u)).f i=𝟙 _
  rw [HomologicalComplex.sub_f_apply,elementaryBoundary_off K p _ i hi hi',sub_zero]
  rfl

def pivotLowImageEquiv
    (hu : basisCoordinate (b (p+1)) iq (K.d p (p+1) (b p ip))=(u:S)) :
    (pivotRemainder K rank b p ip iq u).X p ≃ₗ[S] LinearMap.ker (pivotLowFunctional K rank b p iq u) :=
  LinearEquiv.ofEq _ _ (by
    rw [pivotProjection_low]
    exact removeFunctional_range _ _ (pivotLowFunctional_basis K rank b p ip iq u hu))

def pivotHighImageEquiv
    (hu : basisCoordinate (b (p+1)) iq (K.d p (p+1) (b p ip))=(u:S)) :
    (pivotRemainder K rank b p ip iq u).X (p+1) ≃ₗ[S] LinearMap.ker (basisCoordinate (b (p+1)) iq) :=
  LinearEquiv.ofEq _ _ (by
    rw [pivotProjection_high]
    exact removeFunctional_range _ _ (by simp only [map_smul,hu,smul_eq_mul,Units.inv_mul]))

def pivotLowBasis
    (hu : basisCoordinate (b (p+1)) iq (K.d p (p+1) (b p ip))=(u:S)) :
    Basis {j : Fin (rank p) // j≠ip} S ((pivotRemainder K rank b p ip iq u).X p) :=
  (splitFunctionalKernelBasis (b p) (pivotLowFunctional K rank b p iq u) ip
    (pivotLowFunctional_basis K rank b p ip iq u hu)).map (pivotLowImageEquiv K rank b p ip iq u hu).symm

def pivotHighBasis
    (hu : basisCoordinate (b (p+1)) iq (K.d p (p+1) (b p ip))=(u:S)) :
    Basis {j : Fin (rank (p+1)) // j≠iq} S ((pivotRemainder K rank b p ip iq u).X (p+1)) :=
  (splitFunctionalKernelBasis (b (p+1)) (basisCoordinate (b (p+1)) iq) iq (by simp)).map
    (pivotHighImageEquiv K rank b p ip iq u hu).symm

end
end MaoLuMinimalization
