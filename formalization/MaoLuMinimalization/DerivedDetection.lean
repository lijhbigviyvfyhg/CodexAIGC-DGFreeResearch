import MaoLuMinimalization.ImageComplex
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {S : Type} [CommRing S]
local instance : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem stalk_probe_composite (K L : CochainComplex (ModuleCat.{0} S) ℤ) (q : ℤ) (f : K⟶L)
    (hK : ∀ j : ℤ, K.d q j=0) (hL : ∀ i : ℤ, L.d i q=0) :
    mkHomFromSingle (𝟙 (K.X q)) (fun j _ => by simp [hK j]) ≫ f ≫
      mkHomToSingle (𝟙 (L.X q)) (fun i _ => by simp [hL i]) =
        (single (ModuleCat S) (ComplexShape.up ℤ) q).map (f.f q) := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i=q
  · subst i
    simp only [HomologicalComplex.comp_f,mkHomFromSingle_f,mkHomToSingle_f,
      single_map_f_self,Category.comp_id,Category.id_comp,Category.assoc]
  · exact (isZero_single_obj_X (ComplexShape.up ℤ) q (K.X q) i hi).eq_of_src _ _

theorem component_ne_zero_implies_derivedMap_ne_zero
    (K L : CochainComplex (ModuleCat.{0} S) ℤ) (q : ℤ) (f : K⟶L)
    (hK : ∀ j : ℤ, K.d q j=0) (hL : ∀ i : ℤ, L.d i q=0) (hf : f.f q≠0) :
    (DerivedCategory.Q (C := ModuleCat S)).map f≠0 := by
  intro hz
  have he := congrArg (DerivedCategory.Q (C := ModuleCat S)).map (stalk_probe_composite K L q f hK hL)
  rw [Functor.map_comp,Functor.map_comp,hz,zero_comp,comp_zero] at he
  have hs : (DerivedCategory.singleFunctor (ModuleCat S) q).map (f.f q)=
      (DerivedCategory.singleFunctor (ModuleCat S) q).map 0 := by
    change (DerivedCategory.Q (C := ModuleCat S)).map
      ((single (ModuleCat S) (ComplexShape.up ℤ) q).map (f.f q))=_
    simpa only [Functor.map_zero] using he.symm
  exact hf ((DerivedCategory.singleFunctor (ModuleCat S) q).map_injective hs)

theorem upper_bound_outgoing_zero (K : CochainComplex (ModuleCat.{0} S) ℤ) (q : ℤ)
    (hhi : ∀ i : ℤ, q < i → IsZero (K.X i)) (j : ℤ) : K.d q j=0 := by
  by_cases hj : q < j
  · exact (hhi j hj).eq_of_tgt _ _
  · exact K.shape q j (by change ¬q+1=j; omega)

theorem lower_bound_incoming_zero (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ)
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (j : ℤ) : K.d j p=0 := by
  by_cases hj : j < p
  · exact (hlo j hj).eq_of_src _ _
  · exact K.shape j p (by change ¬j+1=p; omega)

theorem shift_lower_bound (K : CochainComplex (ModuleCat.{0} S) ℤ) (p n : ℤ)
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (i : ℤ) (hi : i < p-n) : IsZero ((K⟦n⟧).X i) :=
  (K.shiftFunctorObjXIso n i (i+n) rfl).isZero_iff.mpr (hlo (i+n) (by omega))

end
end MaoLuMinimalization
