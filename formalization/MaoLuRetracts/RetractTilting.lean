import MaoLuRetracts.TruncatedDerivedModel
import MaoLuTensorShift.NormalFormShift

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module DGAlgebra
open MaoLuKoszulDual MaoLuBimod MaoLuExactModels MaoLuConstantModules MaoLuLocalTilting
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] [IsLocalRing S]
local instance retractTiltingDerivedCategory (T : Type) [CommRing T] :
    HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _

theorem finite_retract_tilting_DG_normal_form (I : Ideal S) (hunit : ∀ a : S, a∉I→IsUnit a)
    (m : ℕ) (hI : I^m=⊥) (c : S) (hc : c≠0) (hann : ∀ a∈I, c*a=0)
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) P)
    (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (hfinite : Set.Finite (Function.support rank))
    (j : ordinaryUnderlying P⟶(DerivedCategory.Q (C := ModuleCat S)).obj K)
    (r : (DerivedCategory.Q (C := ModuleCat S)).obj K⟶ordinaryUnderlying P)
    (hjr : j≫r=𝟙 (ordinaryUnderlying P)) :
    ∃ n : ℤ, Nonempty ((derivedForgetRightAction (constantAlgebra (R := k) S) (constantAlgebra S)).obj P ≅
      (((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))⟦n⟧)) := by
  obtain ⟨L,s,a,hfiniteL,⟨v⟩⟩ := finite_free_derived_retract_model I hunit m hI K rank b hfinite
    (ordinaryUnderlying P) j r hjr
  exact MaoLuTensorShift.finite_free_tilting_DG_normal_form I hunit c hc hann P hP L s a hfiniteL v

end
end MaoLuRetracts
