import MaoLuTensorShift.FiniteFreeTilting

namespace MaoLuTensorShift
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module DGAlgebra
open MaoLuKoszulDual MaoLuBimod MaoLuExactModels MaoLuConstantModules MaoLuLocalTilting
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] [Nontrivial S]
local instance normalFormShiftDerivedCategory (T : Type) [CommRing T] :
    HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _

/-- The shift convention is computed in the actual ordinary/DG comparison. -/
def ordinaryShiftedRegularIso (p : ℤ) :
    (ordinaryDerivedEquivalence (R := k) (S := S)).functor.obj
      (((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))⟦-p⟧) ≅
    (DerivedCategory.Q (C := ModuleCat S)).obj
      ((single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S)) :=
  ((ordinaryDerivedEquivalence (R := k) (S := S)).functor.commShiftIso (-p)).app _ ≪≫
    (shiftFunctor (DerivedCategory (ModuleCat S)) (-p)).mapIso regularDerivedOrdinaryIso ≪≫
    ((DerivedCategory.Q.commShiftIso (-p)).app _).symm ≪≫
    DerivedCategory.Q.mapIso
      (((CochainComplex.singleFunctors (ModuleCat S)).shiftIso (-p) p 0 (by omega)).app _)

/-- A finite free ordinary model of an actual tilting object gives an actual
DG-derived left-module shift. Existence of the finite free model is explicit. -/
theorem finite_free_tilting_DG_normal_form (I : Ideal S) (hunit : ∀ a : S, a∉I→IsUnit a)
    (c : S) (hc : c≠0) (hann : ∀ a∈I, c*a=0)
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) P)
    (K : CochainComplex (ModuleCat S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat S)).obj K≅ordinaryUnderlying P) :
    ∃ n : ℤ, Nonempty ((derivedForgetRightAction (constantAlgebra (R := k) S) (constantAlgebra S)).obj P ≅
      (((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))⟦n⟧)) := by
  obtain ⟨p,⟨v⟩⟩ := finite_free_tilting_ordinary_normal_form I hunit c hc hann P hP K rank b hfinite e
  exact ⟨-p,⟨(ordinaryDerivedEquivalence (R := k) (S := S)).functor.preimageIso
    (v ≪≫ (ordinaryShiftedRegularIso p).symm)⟩⟩

theorem truncated3_finite_free_tilting_DG_normal_form
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) (constantAlgebra (MaoLuExt.Truncated k 3)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 3)) P)
    (K : CochainComplex (ModuleCat (MaoLuExt.Truncated k 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 3) (K.X i))
    (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 3))).obj K≅ordinaryUnderlying P) :
    ∃ n : ℤ, Nonempty ((derivedForgetRightAction (constantAlgebra (R := k) (MaoLuExt.Truncated k 3))
      (constantAlgebra (MaoLuExt.Truncated k 3))).obj P ≅
      (((toDerived (constantAlgebra (MaoLuExt.Truncated k 3))).obj
        (regularModule (constantAlgebra (MaoLuExt.Truncated k 3))))⟦n⟧)) :=
  finite_free_tilting_DG_normal_form (RingHom.ker (MaoLuInvariants.constant3 (k := k)).toRingHom)
    (fun x hx => (MaoLuInvariants.isUnit_iff_constant3 x).mpr hx)
    (truncatedSocle k 3) (truncatedSocle_ne_zero k 3 (by decide)) (truncatedSocle3_ann k)
    P hP K rank b hfinite e

theorem truncated4_finite_free_tilting_DG_normal_form
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) (constantAlgebra (MaoLuExt.Truncated k 4)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 4)) P)
    (K : CochainComplex (ModuleCat (MaoLuExt.Truncated k 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 4) (K.X i))
    (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 4))).obj K≅ordinaryUnderlying P) :
    ∃ n : ℤ, Nonempty ((derivedForgetRightAction (constantAlgebra (R := k) (MaoLuExt.Truncated k 4))
      (constantAlgebra (MaoLuExt.Truncated k 4))).obj P ≅
      (((toDerived (constantAlgebra (MaoLuExt.Truncated k 4))).obj
        (regularModule (constantAlgebra (MaoLuExt.Truncated k 4))))⟦n⟧)) :=
  finite_free_tilting_DG_normal_form (RingHom.ker (MaoLuInvariants.constant4 (k := k)).toRingHom)
    (fun x hx => (MaoLuInvariants.isUnit_iff_constant4 x).mpr hx)
    (truncatedSocle k 4) (truncatedSocle_ne_zero k 4 (by decide)) (truncatedSocle4_ann k)
    P hP K rank b hfinite e

end
end MaoLuTensorShift
