import MaoLuMinimalization.ImageComplex

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {S : Type} [CommRing S]

def imageComponentEquivOfId (K : CochainComplex (ModuleCat.{0} S) ℤ) (e : K⟶K) (i : ℤ)
    (hi : e.f i=𝟙 _) : (imageComplex K e).X i ≃ₗ[S] K.X i :=
  LinearEquiv.ofBijective (LinearMap.range (e.f i).hom).subtype ⟨Subtype.coe_injective,by
    intro x
    refine ⟨⟨x,⟨x,?_⟩⟩,rfl⟩
    change e.f i x=x
    rw [hi]
    rfl⟩

theorem imageComponent_isZero (K : CochainComplex (ModuleCat.{0} S) ℤ) (e : K⟶K) (i : ℤ)
    (hi : IsZero (K.X i)) : IsZero ((imageComplex K e).X i) := by
  letI : Subsingleton (K.X i) := ModuleCat.subsingleton_of_isZero hi
  change IsZero (ModuleCat.of S (LinearMap.range (e.f i).hom))
  exact ModuleCat.isZero_of_subsingleton _

end
end MaoLuMinimalization
