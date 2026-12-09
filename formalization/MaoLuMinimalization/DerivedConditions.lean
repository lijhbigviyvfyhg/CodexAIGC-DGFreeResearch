import MaoLuMinimalization.DerivedDetection
import MaoLuMinimalization.HomotopyInvariance

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S]
local instance : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

def HasNoNegativeDerivedSelfHom (K : CochainComplex (ModuleCat.{0} S) ℤ) : Prop :=
  ∀ n : ℤ, n < 0 → Subsingleton
    ((DerivedCategory.Q (C := ModuleCat S)).obj K ⟶ (DerivedCategory.Q (C := ModuleCat S)).obj (K⟦n⟧))

def HasCommutativeDerivedEnd (K : CochainComplex (ModuleCat.{0} S) ℤ) : Prop :=
  ∀ f g : (DerivedCategory.Q (C := ModuleCat S)).obj K ⟶
    (DerivedCategory.Q (C := ModuleCat S)).obj K, f ≫ g=g ≫ f

def derivedIsoOfHomotopyEquiv {K L : CochainComplex (ModuleCat.{0} S) ℤ} (e : HomotopyEquiv K L) :
    (DerivedCategory.Q (C := ModuleCat S)).obj K ≅ (DerivedCategory.Q (C := ModuleCat S)).obj L :=
  ((DerivedCategory.quotientCompQhIso (ModuleCat S)).app K).symm ≪≫
    (DerivedCategory.Qh (C := ModuleCat S)).mapIso (HomotopyCategory.isoOfHomotopyEquiv e) ≪≫
      (DerivedCategory.quotientCompQhIso (ModuleCat S)).app L

def derivedShiftIso {K L : CochainComplex (ModuleCat.{0} S) ℤ}
    (e : (DerivedCategory.Q (C := ModuleCat S)).obj K ≅ (DerivedCategory.Q (C := ModuleCat S)).obj L)
    (n : ℤ) : (DerivedCategory.Q (C := ModuleCat S)).obj (K⟦n⟧) ≅
      (DerivedCategory.Q (C := ModuleCat S)).obj (L⟦n⟧) :=
  ((DerivedCategory.Q (C := ModuleCat S)).commShiftIso n).app K ≪≫
    (shiftFunctor (DerivedCategory (ModuleCat S)) n).mapIso e ≪≫
      (((DerivedCategory.Q (C := ModuleCat S)).commShiftIso n).app L).symm

theorem noNegativeDerivedSelfHom_of_iso {K L : CochainComplex (ModuleCat.{0} S) ℤ}
    (e : (DerivedCategory.Q (C := ModuleCat S)).obj K ≅ (DerivedCategory.Q (C := ModuleCat S)).obj L)
    (hneg : HasNoNegativeDerivedSelfHom K) : HasNoNegativeDerivedSelfHom L := by
  intro n hn
  exact ⟨fun f g => (e.homCongr (derivedShiftIso e n)).symm.injective ((hneg n hn).elim _ _)⟩

theorem commutativeDerivedEnd_of_iso {K L : CochainComplex (ModuleCat.{0} S) ℤ}
    (e : (DerivedCategory.Q (C := ModuleCat S)).obj K ≅ (DerivedCategory.Q (C := ModuleCat S)).obj L)
    (hcomm : HasCommutativeDerivedEnd K) : HasCommutativeDerivedEnd L := by
  intro f g
  apply (cancel_epi e.hom).mp
  apply (cancel_mono e.inv).mp
  have he := hcomm (e.hom ≫ f ≫ e.inv) (e.hom ≫ g ≫ e.inv)
  simpa only [Category.assoc,Iso.inv_hom_id_assoc] using he

theorem derived_isZero_of_isZero (K : CochainComplex (ModuleCat.{0} S) ℤ)
    (hK : IsZero K) : IsZero ((DerivedCategory.Q (C := ModuleCat S)).obj K) := by
  let Q := DerivedCategory.Q (C := ModuleCat S)
  apply (IsZero.iff_id_eq_zero (Q.obj K)).mpr
  rw [←Q.map_id,hK.eq_of_src (𝟙 K) 0,Functor.map_zero]

theorem supportedAt_derivedMap_injective (K : CochainComplex (ModuleCat.{0} S) ℤ)
    (p : ℤ) (hs : SupportedAt K p) : Function.Injective
      (fun f : K⟶K => (DerivedCategory.Q (C := ModuleCat S)).map f) := by
  intro f g hfg
  have hlo : ∀ i : ℤ, i < p → IsZero (K.X i) := fun i hi => hs i (by omega)
  have hhi : ∀ i : ℤ, p < i → IsZero (K.X i) := fun i hi => hs i (by omega)
  have hc : (f-g).f p=0 := by
    by_contra he
    apply component_ne_zero_implies_derivedMap_ne_zero K K p (f-g)
      (upper_bound_outgoing_zero K p hhi) (lower_bound_incoming_zero K p hlo) he
    simp only [Functor.map_sub,hfg,sub_self]
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i=p
  · subst i
    exact sub_eq_zero.mp hc
  · exact (hs i hi).eq_of_src _ _

theorem supportedAt_derivedComm_implies_homotopyComm (K : CochainComplex (ModuleCat.{0} S) ℤ)
    (p : ℤ) (hs : SupportedAt K p) (hcomm : HasCommutativeDerivedEnd K) : HasCommutativeHomotopyEnd K := by
  let Q := HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)
  let D := DerivedCategory.Q (C := ModuleCat S)
  intro f g
  obtain ⟨f,rfl⟩ := Q.map_surjective f
  obtain ⟨g,rfl⟩ := Q.map_surjective g
  rw [←Functor.map_comp,←Functor.map_comp]
  congr 1
  apply supportedAt_derivedMap_injective K p hs
  simpa only [Functor.map_comp] using hcomm (D.map f) (D.map g)

end
end MaoLuMinimalization
