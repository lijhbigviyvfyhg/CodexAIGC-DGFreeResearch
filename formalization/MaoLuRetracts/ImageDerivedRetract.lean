import MaoLuRetracts.DerivedIdempotents
import MaoLuRetracts.ImageFiniteFree

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
open MaoLuLocalTilting MaoLuMinimalization
noncomputable section
variable {S : Type} [CommRing S]
local instance imageDerivedRetractDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

def imageDerivedRetractIso (K : CochainComplex (ModuleCat.{0} S) ℤ) (f : End K) (hf : f≫f=f)
    (X : DerivedCategory (ModuleCat.{0} S))
    (j : X⟶(DerivedCategory.Q (C := ModuleCat.{0} S)).obj K)
    (r : (DerivedCategory.Q (C := ModuleCat.{0} S)).obj K⟶X)
    (hjr : j≫r=𝟙 X)
    (hrep : (DerivedCategory.Q (C := ModuleCat.{0} S)).map f=r≫j) :
    (DerivedCategory.Q (C := ModuleCat.{0} S)).obj (imageComplex K f)≅X := by
  let Q := DerivedCategory.Q (C := ModuleCat.{0} S)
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


end
end MaoLuRetracts
