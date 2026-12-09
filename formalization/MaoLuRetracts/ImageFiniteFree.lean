import MaoLuRetracts.ImageRetract

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
open MaoLuLocalTilting MaoLuMinimalization
noncomputable section
variable {S : Type} [CommRing S] [IsLocalRing S]

theorem image_component_finite (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (f : End K) (i : ℤ) :
    Module.Finite S ((imageComplex K f).X i) := by
  letI : Module.Finite S (K.X i) := Module.Finite.of_basis (b i)
  exact inferInstanceAs (Module.Finite S (LinearMap.range (f.f i).hom))

theorem image_component_projective (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (f : End K) (hf : f≫f=f) (i : ℤ) :
    Module.Projective S ((imageComplex K f).X i) := by
  letI : Module.Free S (K.X i) := Module.Free.of_basis (b i)
  apply Module.Projective.of_split ((imageInclusion K f).f i).hom
    ((imageProjection K f).f i).hom
  exact congrArg (fun z => (z.f i).hom) (imageInclusion_projection K f hf)

theorem image_component_free (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (f : End K) (hf : f≫f=f) (i : ℤ) :
    Module.Free S ((imageComplex K f).X i) := by
  letI := image_component_finite K rank b f i
  letI := image_component_projective K rank b f hf i
  exact Module.free_of_flat_of_isLocalRing

def imageRank (K : CochainComplex (ModuleCat.{0} S) ℤ) (f : End K) (i : ℤ) : ℕ :=
  Module.finrank S ((imageComplex K f).X i)

def imageBasis (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (f : End K) (hf : f≫f=f) (i : ℤ) :
    Basis (Fin (imageRank K f i)) S ((imageComplex K f).X i) := by
  letI := image_component_finite K rank b f i
  letI := image_component_free K rank b f hf i
  exact Module.finBasis S _

theorem imageRank_eq_zero_of_rank_zero (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (f : End K) (i : ℤ) (hi : rank i=0) :
    imageRank K f i=0 := by
  have hz := component_isZero_of_rank_zero K rank b i hi
  letI : Subsingleton (K.X i) := ModuleCat.isZero_iff_subsingleton.mp hz
  exact Module.finrank_zero_of_subsingleton (R := S) (M := LinearMap.range (f.f i).hom)

theorem imageRank_finite_support (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (f : End K)
    (hfinite : Set.Finite (Function.support rank)) : Set.Finite (Function.support (imageRank K f)) := by
  apply hfinite.subset
  intro i hi
  exact fun hz => hi (imageRank_eq_zero_of_rank_zero K rank b f i hz)

end
end MaoLuRetracts
