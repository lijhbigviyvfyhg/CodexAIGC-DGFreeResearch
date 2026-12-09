import MaoLuRetracts.OrdinaryKProjective
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex CategoryTheory.Pretriangulated
noncomputable section
variable {C : Type*} [Category C] [Abelian C]

theorem ordinaryProjective_postcomp_bijective {P X Y : HomotopyCategory C (ComplexShape.up ℤ)}
    (hP : HomotopyProjective P) (s : X⟶Y)
    (hs : HomotopyCategory.quasiIso C (ComplexShape.up ℤ) s) :
    Function.Bijective (fun f : P⟶X => f≫s) := by
  rw [HomotopyCategory.quasiIso_eq_subcategoryAcyclic_W] at hs
  constructor
  · intro f g hfg
    change f≫s=g≫s at hfg
    obtain ⟨Z,b,c,hT,hZ⟩ := ((HomotopyCategory.subcategoryAcyclic C).trW_iff' s).mp hs
    have h : (f-g)≫s=0 := by rw [Preadditive.sub_comp,hfg,sub_self]
    obtain ⟨k,hk⟩ := Triangle.coyoneda_exact₂ (Triangle.mk b s c) hT (f-g) h
    have hz : f-g=0 := by rw [hk,(hP Z hZ).elim k 0,zero_comp]
    exact sub_eq_zero.mp hz
  · intro f
    obtain ⟨Z,b,c,hT,hZ⟩ := hs
    obtain ⟨g,hg⟩ := Triangle.coyoneda_exact₂ (Triangle.mk s b c) hT f ((hP Z hZ).elim _ _)
    exact ⟨g,hg.symm⟩

variable [HasDerivedCategory C]

theorem ordinaryProjective_Qh_map_bijective {P M : HomotopyCategory C (ComplexShape.up ℤ)}
    (hP : HomotopyProjective P) :
    Function.Bijective ((DerivedCategory.Qh (C := C)).map :
      (P⟶M)→((DerivedCategory.Qh (C := C)).obj P⟶(DerivedCategory.Qh (C := C)).obj M)) := by
  let Q := DerivedCategory.Qh (C := C)
  let W := HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
  constructor
  · intro f g hfg
    obtain ⟨M',s,hs,h⟩ := (MorphismProperty.map_eq_iff_postcomp Q W f g).mp hfg
    exact (ordinaryProjective_postcomp_bijective hP s hs).injective h
  · intro f
    obtain ⟨φ,hφ⟩ := Localization.exists_rightFraction Q W f
    obtain ⟨N,s,hs,a,rfl⟩ := φ.cases
    letI : IsIso (Q.map s) := Localization.inverts Q W s hs
    obtain ⟨t,ht⟩ := (ordinaryProjective_postcomp_bijective hP s hs).surjective (𝟙 P)
    change t≫s=𝟙 P at ht
    have ht' : Q.map t=inv (Q.map s) := by
      apply (cancel_mono (Q.map s)).mp
      rw [←Q.map_comp,ht,Q.map_id,IsIso.inv_hom_id]
    exact ⟨t≫a,by rw [Q.map_comp,ht']; exact hφ.symm⟩

end
end MaoLuRetracts
