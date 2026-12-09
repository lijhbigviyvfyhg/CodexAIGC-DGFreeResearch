import MaoLuRetracts.ImageDerivedRetract

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
open MaoLuLocalTilting MaoLuMinimalization
noncomputable section
variable {S : Type} [CommRing S] [IsLocalRing S]
local instance derivedFiniteModelDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) :=
  HasDerivedCategory.standard _

/-- An actual derived retract of a bounded finite free complex has an actual
bounded finite free model over a local ring with the indicated nilpotent ideal.
No caller supplies a chain lift, a minimal model or a strict idempotent. -/
theorem finite_free_derived_retract_model (I : Ideal S) (hunit : ∀ a : S, a∉I→IsUnit a)
    (n : ℕ) (hI : I^n=⊥)
    (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (hfinite : Set.Finite (Function.support rank))
    (X : DerivedCategory (ModuleCat.{0} S))
    (j : X⟶(DerivedCategory.Q (C := ModuleCat S)).obj K)
    (r : (DerivedCategory.Q (C := ModuleCat S)).obj K⟶X) (hjr : j≫r=𝟙 X) :
    ∃ (L : CochainComplex (ModuleCat.{0} S) ℤ) (s : ℤ→ℕ)
      (_ : ∀ i : ℤ, Basis (Fin (s i)) S (L.X i)), Set.Finite (Function.support s) ∧
        Nonempty ((DerivedCategory.Q (C := ModuleCat S)).obj L≅X) := by
  obtain ⟨M,t,c,ht,hmin,⟨e⟩⟩ := finite_minimal_model I hunit K rank b hfinite
  let v := derivedIsoOfHomotopyEquiv e
  let j' := j≫v.hom
  let r' := v.inv≫r
  have hv : j'≫r'=𝟙 X := by
    simpa only [j',r',Category.assoc,Iso.hom_inv_id_assoc] using hjr
  have he : (r'≫j')≫(r'≫j')=r'≫j' := by
    rw [Category.assoc,←Category.assoc j',hv,Category.id_comp]
  obtain ⟨f,hf,hrep⟩ := derived_strict_idempotent_lift M t c ht I hmin n hI (r'≫j') he
  exact ⟨imageComplex M f,imageRank M f,imageBasis M t c f hf,
    imageRank_finite_support M t c f ht,⟨imageDerivedRetractIso M f hf X j' r' hv hrep⟩⟩

end
end MaoLuRetracts
