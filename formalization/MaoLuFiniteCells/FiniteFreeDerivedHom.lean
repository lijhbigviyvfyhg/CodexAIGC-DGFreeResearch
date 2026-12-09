import MaoLuFiniteCells.FiniteFreeComplexes

namespace MaoLuFiniteCells
open CategoryTheory HomologicalComplex Module
noncomputable section
variable {S : Type} [CommRing S] [Nontrivial S]
local instance finiteFreeDerivedHomCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem finiteFree_DQ_map_surjective {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (hK : FiniteFreeComplex K) (L : CochainComplex (ModuleCat.{0} S) ℤ) :
    Function.Surjective ((DerivedCategory.Q (C := ModuleCat S)).map :
      (K⟶L)→((DerivedCategory.Q (C := ModuleCat S)).obj K⟶(DerivedCategory.Q (C := ModuleCat S)).obj L)) := by
  obtain ⟨rank,⟨b⟩,hfinite⟩ := hK
  intro u
  let E := DerivedCategory.quotientCompQhIso (ModuleCat S)
  let w := (E.app K).hom≫u≫(E.app L).inv
  obtain ⟨h,hh⟩ := (MaoLuRetracts.boundedFree_Qh_map_bijective K rank b hfinite _).surjective w
  obtain ⟨f,rfl⟩ := (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).map_surjective h
  refine ⟨f,?_⟩
  apply (cancel_epi (E.app K).hom).mp
  have hf : (DerivedCategory.Qh (C := ModuleCat S)).map
      ((HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).map f)≫(E.app L).hom=
      (E.app K).hom≫(DerivedCategory.Q (C := ModuleCat S)).map f := E.hom.naturality f
  rw [←hf,hh]
  simp only [w,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end
end MaoLuFiniteCells
