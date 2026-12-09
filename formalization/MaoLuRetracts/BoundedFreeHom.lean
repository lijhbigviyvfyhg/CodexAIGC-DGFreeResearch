import MaoLuRetracts.OrdinaryResolving
import MaoLuLocalTilting.FiniteSupport

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
open MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S] [Nontrivial S]
local instance boundedFreeHomDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) :=
  HasDerivedCategory.standard _
variable (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (hfinite : Set.Finite (Function.support rank))
include b hfinite

theorem boundedFree_homotopy_projective :
    HomotopyProjective ((HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj K) := by
  letI (i : ℤ) : Projective (K.X i) := ModuleCat.projective_of_free (b i)
  obtain ⟨p,hp⟩ := hfinite.bddAbove
  apply bounded_homotopy_projective K p
  intro i hi
  apply component_isZero_of_rank_zero K rank b i
  by_contra hr
  exact (not_le_of_gt hi) (hp hr)

theorem boundedFree_Qh_map_bijective (M : HomotopyCategory (ModuleCat S) (ComplexShape.up ℤ)) :
    Function.Bijective ((DerivedCategory.Qh (C := ModuleCat S)).map :
      ((HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj K⟶M)→
        ((DerivedCategory.Qh (C := ModuleCat S)).obj
          ((HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj K)⟶
            (DerivedCategory.Qh (C := ModuleCat S)).obj M)) :=
  ordinaryProjective_Qh_map_bijective (boundedFree_homotopy_projective K rank b hfinite)

def homotopyOfDerivedEq (L : CochainComplex (ModuleCat.{0} S) ℤ) (f g : K⟶L)
    (hfg : (DerivedCategory.Q (C := ModuleCat S)).map f=(DerivedCategory.Q (C := ModuleCat S)).map g) :
    Homotopy f g := by
  let E := DerivedCategory.quotientCompQhIso (ModuleCat S)
  have h : (DerivedCategory.Qh (C := ModuleCat S)).map
      ((HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).map f)=
    (DerivedCategory.Qh (C := ModuleCat S)).map
      ((HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).map g) := by
    apply (cancel_mono (E.hom.app L)).mp
    have hf : (DerivedCategory.Qh (C := ModuleCat S)).map
        ((HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).map f)≫E.hom.app L=
      E.hom.app K≫(DerivedCategory.Q (C := ModuleCat S)).map f := E.hom.naturality f
    have hg : (DerivedCategory.Qh (C := ModuleCat S)).map
        ((HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).map g)≫E.hom.app L=
      E.hom.app K≫(DerivedCategory.Q (C := ModuleCat S)).map g := E.hom.naturality g
    rw [hf,hg,hfg]
  exact HomotopyCategory.homotopyOfEq f g
    ((boundedFree_Qh_map_bijective K rank b hfinite _).injective h)

theorem boundedFree_derivedEnd_surjective : Function.Surjective
    ((DerivedCategory.Q (C := ModuleCat S)).map : End K→End ((DerivedCategory.Q (C := ModuleCat S)).obj K)) := by
  intro u
  let E := (DerivedCategory.quotientCompQhIso (ModuleCat S)).app K
  let w := E.hom≫u≫E.inv
  obtain ⟨h,hh⟩ := (boundedFree_Qh_map_bijective K rank b hfinite _).surjective w
  obtain ⟨f,rfl⟩ := (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).map_surjective h
  refine ⟨f,?_⟩
  apply (cancel_epi E.hom).mp
  have hf : (DerivedCategory.Qh (C := ModuleCat S)).map
      ((HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).map f)≫E.hom=
    E.hom≫(DerivedCategory.Q (C := ModuleCat S)).map f :=
      (DerivedCategory.quotientCompQhIso (ModuleCat S)).hom.naturality f
  rw [←hf,hh]
  simp only [w,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end
end MaoLuRetracts
