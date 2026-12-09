import MaoLuRetracts.StrictIdempotents

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
open MaoLuLocalTilting MaoLuMinimalization
noncomputable section
variable {S : Type} [CommRing S]

/-- The image of a strict chain idempotent realizes the corresponding actual
homotopy retract, with its inclusion and projection maps. -/
def imageHomotopyRetractIso (K : CochainComplex (ModuleCat.{0} S) ℤ) (f : End K) (hf : f≫f=f)
    (X : HomotopyCategory (ModuleCat.{0} S) (ComplexShape.up ℤ))
    (j : X⟶(HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K)
    (r : (HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K⟶X)
    (hjr : j≫r=𝟙 X)
    (hrep : (HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).map f=r≫j) :
    (HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).obj (imageComplex K f)≅X := by
  let Q := HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)
  let a := Q.map (imageInclusion K f)
  let p := Q.map (imageProjection K f)
  have hap : a≫p=𝟙 _ := by
    rw [←Q.map_comp,imageInclusion_projection K f hf,Q.map_id]
  have hpa : p≫a=r≫j := by
    rw [←Q.map_comp,imageProjection_inclusion K f,hrep]
  refine ⟨a≫r,j≫p,?_,?_⟩
  · calc
      (a≫r)≫(j≫p)=a≫(r≫j)≫p := by simp only [Category.assoc]
      _=a≫(p≫a)≫p := by rw [hpa]
      _=(a≫p)≫(a≫p) := by simp only [Category.assoc]
      _=𝟙 _ := by rw [hap,Category.id_comp]
  · calc
      (j≫p)≫(a≫r)=j≫(p≫a)≫r := by simp only [Category.assoc]
      _=j≫(r≫j)≫r := by rw [hpa]
      _=(j≫r)≫(j≫r) := by simp only [Category.assoc]
      _=𝟙 _ := by rw [hjr,Category.id_comp]

theorem minimal_homotopy_retract_image (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))
    (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I) (n : ℕ) (hI : I^n=⊥)
    (X : HomotopyCategory (ModuleCat.{0} S) (ComplexShape.up ℤ))
    (j : X⟶(HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K)
    (r : (HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K⟶X)
    (hjr : j≫r=𝟙 X) :
    ∃ f : End K, f≫f=f ∧ Nonempty
      ((HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).obj (imageComplex K f)≅X) := by
  have he : (r≫j)≫(r≫j)=r≫j := by
    rw [Category.assoc,←Category.assoc j,hjr,Category.id_comp]
  obtain ⟨f,hf,hrep⟩ := strict_idempotent_lift K rank b I hmin n hI (r≫j) he
  exact ⟨f,hf,⟨imageHomotopyRetractIso K f hf X j r hjr hrep⟩⟩

end
end MaoLuRetracts
