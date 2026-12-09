import MaoLuRetracts.BoundedFreeHom
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Basis.Prod

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
noncomputable section
variable {S : Type} [CommRing S] [Nontrivial S]

def FiniteFreeComplex (K : CochainComplex (ModuleCat.{0} S) ℤ) : Prop :=
  ∃ r : ℤ→ℕ, Nonempty (∀ i : ℤ, Basis (Fin (r i)) S (K.X i)) ∧
    Set.Finite (Function.support r)

theorem finite_support_translate (r : ℤ→ℕ) (hr : Set.Finite (Function.support r)) (n : ℤ) :
    Set.Finite (Function.support (fun i => r (i+n))) :=
  Set.Finite.preimage (fun _ _ _ _ h => by omega) hr

theorem finiteFreeComplex_shift {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (hK : FiniteFreeComplex K) (n : ℤ) : FiniteFreeComplex (K⟦n⟧) := by
  obtain ⟨r,⟨b⟩,hr⟩ := hK
  exact ⟨fun i => r (i+n),⟨fun i => b (i+n)⟩,finite_support_translate r hr n⟩

def coneComponentLinearEquiv {K L : CochainComplex (ModuleCat.{0} S) ℤ} (f : K⟶L) (p : ℤ) :
    (CochainComplex.mappingCone f).X p≃ₗ[S](K.X (p+1)×L.X p) :=
  (homotopyCofiber.XIsoBiprod f p (p+1) rfl≪≫ModuleCat.biprodIsoProd _ _).toLinearEquiv

def coneFiniteBasis {K L : CochainComplex (ModuleCat.{0} S) ℤ} (f : K⟶L)
    (r s : ℤ→ℕ) (bK : ∀ i : ℤ, Basis (Fin (r i)) S (K.X i))
    (bL : ∀ i : ℤ, Basis (Fin (s i)) S (L.X i)) (p : ℤ) :
    Basis (Fin (r (p+1)+s p)) S ((CochainComplex.mappingCone f).X p) :=
  (((bK (p+1)).prod (bL p)).map (coneComponentLinearEquiv f p).symm).reindex finSumFinEquiv

theorem coneRank_finite_support (r s : ℤ→ℕ) (hr : Set.Finite (Function.support r))
    (hs : Set.Finite (Function.support s)) :
    Set.Finite (Function.support (fun i => r (i+1)+s i)) := by
  apply ((finite_support_translate r hr 1).union hs).subset
  intro i hi
  by_contra hout
  have hnot : i∉Function.support (fun i => r (i+1)) ∧ i∉Function.support s := not_or.mp hout
  have hri : r (i+1)=0 := by simpa only [Function.mem_support,not_not] using hnot.1
  have hsi : s i=0 := by simpa only [Function.mem_support,not_not] using hnot.2
  exact hi (by change r (i+1)+s i=0; rw [hri,hsi])

theorem finiteFreeComplex_cone {K L : CochainComplex (ModuleCat.{0} S) ℤ}
    (hK : FiniteFreeComplex K) (hL : FiniteFreeComplex L) (f : K⟶L) :
    FiniteFreeComplex (CochainComplex.mappingCone f) := by
  obtain ⟨r,⟨bK⟩,hr⟩ := hK
  obtain ⟨s,⟨bL⟩,hs⟩ := hL
  exact ⟨fun i => r (i+1)+s i,⟨coneFiniteBasis f r s bK bL⟩,coneRank_finite_support r s hr hs⟩

end
end MaoLuFiniteCells
