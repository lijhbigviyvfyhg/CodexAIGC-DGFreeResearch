import MaoLuFiniteHom

namespace MaoLuDerivedObstruction
open CategoryTheory CategoryTheory.Limits HomologicalComplex DGAlgebra
open MaoLuKoszulDual MaoLuConstantModules MaoLuExactModels MaoLuFiniteCells MaoLuTensorShift
noncomputable section
variable (k : Type) [Field k]
local instance obstructionOrdinaryDerivedCategory (S : Type) [CommRing S] :
    HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

/-- Compactness supplies the actual finite free model; the hypotheses concern
only the object's genuine self-Hom spaces and endomorphisms. -/
theorem truncated4_compact_ordinary_normal_form
    (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated k 4)))
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hne : ¬ IsZero X)
    (hneg : NoNegativeSelfHom X) (hcomm : CommutativeEnd X) :
    ∃ p : ℤ, Nonempty (X ≅ (DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 4))).obj
      ((single (ModuleCat (MaoLuExt.Truncated k 4)) (ComplexShape.up ℤ) p).obj
        (ModuleCat.of (MaoLuExt.Truncated k 4) (MaoLuExt.Truncated k 4)))) := by
  obtain ⟨K, r, b, hr, ⟨e⟩⟩ := truncated4_every_compact_finite_model k X hX
  have hneK : ¬ IsZero ((DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 4))).obj K) :=
    fun hz => hne (e.isZero_iff.mp hz)
  have hnegK : MaoLuMinimalization.HasNoNegativeDerivedSelfHom K :=
    (cochain_noNegative_iff K).mp (noNegativeSelfHom_of_iso e.symm hneg)
  have hcommK : MaoLuMinimalization.HasCommutativeDerivedEnd K :=
    commutativeEnd_of_iso e.symm hcomm
  obtain ⟨p, ⟨v⟩⟩ := MaoLuMinimalization.truncated4_finite_free_derived_normal_form
    k K r b hr hneK hnegK hcommK
  exact ⟨p, ⟨e.symm ≪≫ v⟩⟩

theorem truncated4_compact_DG_normal_form
    (X : Derived (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)))
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hne : ¬ IsZero X)
    (hneg : NoNegativeSelfHom X) (hcomm : CommutativeEnd X) :
    ∃ n : ℤ, Nonempty (X ≅
      ((toDerived (constantAlgebra (R := k) (MaoLuExt.Truncated k 4))).obj
        (regularModule (constantAlgebra (MaoLuExt.Truncated k 4))))⟦n⟧) := by
  let E := ordinaryDerivedEquivalence (R := k) (S := MaoLuExt.Truncated k 4)
  obtain ⟨p, ⟨v⟩⟩ := truncated4_compact_ordinary_normal_form k (E.functor.obj X)
    (MaoLuTiltingAction.compact_map_equivalence E hX)
    (nonzero_map_equivalence E X hne)
    (noNegativeSelfHom_map_equivalence E X hneg)
    (commutativeEnd_map_equivalence E X hcomm)
  exact ⟨-p, ⟨E.functor.preimageIso
    (v ≪≫ (ordinaryShiftedRegularIso (k := k) (S := MaoLuExt.Truncated k 4) p).symm)⟩⟩

end
end MaoLuDerivedObstruction
