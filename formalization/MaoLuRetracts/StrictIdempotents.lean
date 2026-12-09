import MaoLuRetracts.MinimalNilpotent
import MaoLuRetracts.TruncatedIdeals

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
open MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S]
variable (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))

def homotopyEndRingHom : End K →+* End ((HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K) where
  toFun f := (HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).map f
  map_one' := CategoryTheory.Functor.map_id _ _
  map_mul' f g := CategoryTheory.Functor.map_comp _ g f
  map_zero' := CategoryTheory.Functor.map_zero _ _ _
  map_add' f g := CategoryTheory.Functor.map_add _

theorem homotopyEnd_kernel_nilpotent (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (n : ℕ) (hI : I^n=⊥) (f : End K) (hf : f∈RingHom.ker (homotopyEndRingHom K)) :
    IsNilpotent f := by
  have he : (HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).map f=
      (HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).map 0 := by
    simpa only [CategoryTheory.Functor.map_zero] using hf
  exact ⟨n,nullHomotopy_nilpotent K rank b I hmin n hI f (HomotopyCategory.homotopyOfEq f 0 he)⟩

/-- Every actual homotopy-category idempotent on a minimal complex lifts to an
actual strict chain idempotent; the nilpotence is proved from the minimal differential. -/
theorem strict_idempotent_lift (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (n : ℕ) (hI : I^n=⊥)
    (e : End ((HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).obj K))
    (he : e≫e=e) :
    ∃ f : End K, f≫f=f ∧ (HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).map f=e := by
  apply exists_isIdempotentElem_eq_of_ker_isNilpotent (homotopyEndRingHom K)
    (homotopyEnd_kernel_nilpotent K rank b I hmin n hI) e
  · exact (HomotopyCategory.quotient (ModuleCat.{0} S) (ComplexShape.up ℤ)).map_surjective e
  · exact he

theorem truncated3_strict_idempotent_lift (k : Type) [Field k]
    (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 3)) ℤ) (r : ℤ→ℕ)
    (a : ∀ i : ℤ, Basis (Fin (r i)) (MaoLuExt.Truncated k 3) (L.X i))
    (hmin : IsMinimalOverIdeal L r a (RingHom.ker (MaoLuInvariants.constant3 (k := k)).toRingHom))
    (e : End ((HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated k 3)) (ComplexShape.up ℤ)).obj L))
    (he : e≫e=e) :
    ∃ f : End L, f≫f=f ∧ (HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated k 3)) (ComplexShape.up ℤ)).map f=e :=
  strict_idempotent_lift L r a _ hmin 3 (constant3_kernel_cube k) e he

theorem truncated4_strict_idempotent_lift (k : Type) [Field k]
    (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 4)) ℤ) (r : ℤ→ℕ)
    (a : ∀ i : ℤ, Basis (Fin (r i)) (MaoLuExt.Truncated k 4) (L.X i))
    (hmin : IsMinimalOverIdeal L r a (RingHom.ker (MaoLuInvariants.constant4 (k := k)).toRingHom))
    (e : End ((HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated k 4)) (ComplexShape.up ℤ)).obj L))
    (he : e≫e=e) :
    ∃ f : End L, f≫f=f ∧ (HomotopyCategory.quotient (ModuleCat.{0} (MaoLuExt.Truncated k 4)) (ComplexShape.up ℤ)).map f=e :=
  strict_idempotent_lift L r a _ hmin 4 (constant4_kernel_fourth k) e he

end
end MaoLuRetracts
