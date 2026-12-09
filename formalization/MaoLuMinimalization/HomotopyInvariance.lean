import MaoLuMinimalization.MinimalModel

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S]
variable {K L : CochainComplex (ModuleCat.{0} S) ℤ}

def quotientShiftIso
    (e : (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj K ≅
      (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj L) (n : ℤ) :
    (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj (K⟦n⟧) ≅
      (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj (L⟦n⟧) :=
  ((HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).commShiftIso n).app K ≪≫
    (shiftFunctor (HomotopyCategory (ModuleCat S) (ComplexShape.up ℤ)) n).mapIso e ≪≫
      (((HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).commShiftIso n).app L).symm

theorem noNegativeSelfHom_of_quotientIso
    (e : (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj K ≅
      (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj L)
    (hneg : HasNoNegativeSelfHom K) : HasNoNegativeSelfHom L := by
  intro n hn
  exact ⟨fun f g => (e.homCongr (quotientShiftIso e n)).symm.injective ((hneg n hn).elim _ _)⟩

theorem commutativeEnd_of_quotientIso
    (e : (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj K ≅
      (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj L)
    (hcomm : HasCommutativeHomotopyEnd K) : HasCommutativeHomotopyEnd L := by
  intro f g
  apply (cancel_epi e.hom).mp
  apply (cancel_mono e.inv).mp
  have he := hcomm (e.hom ≫ f ≫ e.inv) (e.hom ≫ g ≫ e.inv)
  simpa only [Category.assoc,Iso.inv_hom_id_assoc] using he

theorem quotient_isZero_of_isZero (K : CochainComplex (ModuleCat.{0} S) ℤ)
    (hK : IsZero K) : IsZero ((HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj K) := by
  let Q := HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)
  apply (IsZero.iff_id_eq_zero (Q.obj K)).mpr
  rw [←Q.map_id,hK.eq_of_src (𝟙 K) 0,Functor.map_zero]

end
end MaoLuMinimalization
