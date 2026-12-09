import MaoLuRetracts.BoundedFreeHom
import MaoLuRetracts.StrictIdempotents

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
open MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S] [Nontrivial S]
local instance derivedIdempotentsDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) :=
  HasDerivedCategory.standard _
variable (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (hfinite : Set.Finite (Function.support rank))

def derivedEndRingHom : End K →+* End ((DerivedCategory.Q (C := ModuleCat S)).obj K) where
  toFun f := (DerivedCategory.Q (C := ModuleCat S)).map f
  map_one' := CategoryTheory.Functor.map_id _ _
  map_mul' f g := CategoryTheory.Functor.map_comp _ g f
  map_zero' := CategoryTheory.Functor.map_zero _ _ _
  map_add' _ _ := CategoryTheory.Functor.map_add _

include hfinite
theorem derivedEnd_kernel_nilpotent (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (n : ℕ) (hI : I^n=⊥) (f : End K) (hf : f∈RingHom.ker (derivedEndRingHom K)) :
    IsNilpotent f := by
  have he : (DerivedCategory.Q (C := ModuleCat S)).map f=
      (DerivedCategory.Q (C := ModuleCat S)).map 0 := by
    simpa only [CategoryTheory.Functor.map_zero] using hf
  exact ⟨n,nullHomotopy_nilpotent K rank b I hmin n hI f
    (homotopyOfDerivedEq K rank b hfinite K f 0 he)⟩

theorem derived_strict_idempotent_lift (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (n : ℕ) (hI : I^n=⊥) (e : End ((DerivedCategory.Q (C := ModuleCat S)).obj K)) (he : e≫e=e) :
    ∃ f : End K, f≫f=f ∧ (DerivedCategory.Q (C := ModuleCat S)).map f=e := by
  apply exists_isIdempotentElem_eq_of_ker_isNilpotent (derivedEndRingHom K)
    (derivedEnd_kernel_nilpotent K rank b hfinite I hmin n hI) e
  · exact boundedFree_derivedEnd_surjective K rank b hfinite e
  · exact he

end
end MaoLuRetracts
