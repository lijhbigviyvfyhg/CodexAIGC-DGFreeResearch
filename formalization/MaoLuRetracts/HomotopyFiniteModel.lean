import MaoLuRetracts.ImageFiniteFree

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
open MaoLuLocalTilting MaoLuMinimalization
noncomputable section
variable {S : Type} [CommRing S] [IsLocalRing S]

/-- An actual homotopy retract of a bounded finite free complex has a bounded
finite free model. The minimal model, strict idempotent and finite free image
are all constructed, rather than supplied as extra hypotheses. -/
theorem finite_free_homotopy_retract_model (I : Ideal S) (hunit : ∀ a : S, a∉I→IsUnit a)
    (n : ℕ) (hI : I^n=⊥)
    (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (hfinite : Set.Finite (Function.support rank))
    (X : HomotopyCategory (ModuleCat.{0} S) (ComplexShape.up ℤ))
    (j : X⟶(HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K)
    (r : (HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K⟶X)
    (hjr : j≫r=𝟙 X) :
    ∃ (L : CochainComplex (ModuleCat.{0} S) ℤ) (s : ℤ→ℕ)
      (_ : ∀ i : ℤ, Basis (Fin (s i)) S (L.X i)), Set.Finite (Function.support s) ∧
        Nonempty ((HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).obj L≅X) := by
  obtain ⟨M,t,c,ht,hmin,⟨e⟩⟩ := finite_minimal_model I hunit K rank b hfinite
  let v := HomotopyCategory.isoOfHomotopyEquiv e
  have hv : (j≫v.hom)≫(v.inv≫r)=𝟙 X := by
    simpa only [Category.assoc,Iso.hom_inv_id_assoc] using hjr
  obtain ⟨f,hf,⟨u⟩⟩ := minimal_homotopy_retract_image M t c I hmin n hI X (j≫v.hom) (v.inv≫r) hv
  exact ⟨imageComplex M f,imageRank M f,imageBasis M t c f hf,
    imageRank_finite_support M t c f ht,⟨u⟩⟩

theorem truncated3_homotopy_retract_model (k : Type) [Field k]
    (K : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 3) (K.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : HomotopyCategory (ModuleCat.{0} (MaoLuExt.Truncated k 3)) (ComplexShape.up ℤ))
    (j : X⟶(HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated k 3)) (ComplexShape.up ℤ)).obj K)
    (r : (HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated k 3)) (ComplexShape.up ℤ)).obj K⟶X)
    (hjr : j≫r=𝟙 X) :
    ∃ (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 3)) ℤ) (s : ℤ→ℕ)
      (_ : ∀ i : ℤ, Basis (Fin (s i)) (MaoLuExt.Truncated k 3) (L.X i)), Set.Finite (Function.support s) ∧
        Nonempty ((HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated k 3)) (ComplexShape.up ℤ)).obj L≅X) := by
  letI := MaoLuInvariants.truncated3_local (k := k)
  exact finite_free_homotopy_retract_model _
    (fun x hx => (MaoLuInvariants.isUnit_iff_constant3 x).mpr hx)
    3 (constant3_kernel_cube k) K rank b hfinite X j r hjr

theorem truncated4_homotopy_retract_model (k : Type) [Field k]
    (K : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 4) (K.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : HomotopyCategory (ModuleCat.{0} (MaoLuExt.Truncated k 4)) (ComplexShape.up ℤ))
    (j : X⟶(HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated k 4)) (ComplexShape.up ℤ)).obj K)
    (r : (HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated k 4)) (ComplexShape.up ℤ)).obj K⟶X)
    (hjr : j≫r=𝟙 X) :
    ∃ (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 4)) ℤ) (s : ℤ→ℕ)
      (_ : ∀ i : ℤ, Basis (Fin (s i)) (MaoLuExt.Truncated k 4) (L.X i)), Set.Finite (Function.support s) ∧
        Nonempty ((HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated k 4)) (ComplexShape.up ℤ)).obj L≅X) := by
  letI := MaoLuInvariants.truncated4_local (k := k)
  exact finite_free_homotopy_retract_model _
    (fun x hx => (MaoLuInvariants.isUnit_iff_constant4 x).mpr hx)
    4 (constant4_kernel_fourth k) K rank b hfinite X j r hjr

end
end MaoLuRetracts
