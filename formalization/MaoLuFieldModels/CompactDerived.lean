import MaoLuFieldModels.CompactGraded
import MaoLuFieldModels.GradedEquivalence
import MaoLuTiltingAction.CompactTransport
import Mathlib.CategoryTheory.Adjunction.Limits

namespace MaoLuFieldModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
noncomputable section
variable {k : Type} [Field k]
local instance compactFieldDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} k) :=
  HasDerivedCategory.standard _

instance fieldDerived_hasColimits : HasColimitsOfSize.{0,0} (DerivedCategory (ModuleCat.{0} k)) :=
  Adjunction.has_colimits_of_equivalence (gradedDerivedEquivalence (k := k)).inverse

instance fieldDerived_hasLimits : HasLimitsOfSize.{0,0} (DerivedCategory (ModuleCat.{0} k)) :=
  Adjunction.has_limits_of_equivalence (gradedDerivedEquivalence (k := k)).inverse

instance gradedDerived_functor_additive : (gradedDerivedEquivalence (k := k)).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

instance gradedDerived_inverse_additive : (gradedDerivedEquivalence (k := k)).inverse.Additive := by
  let E := gradedDerivedEquivalence (k := k)
  letI : (E.inverse⋙E.functor).Additive := Functor.additive_of_iso E.counitIso.symm
  exact Functor.additive_of_comp_faithful E.inverse E.functor

theorem compact_graded_of_derived_image (V : GradedObject ℤ (ModuleCat.{0} k))
    (hV : MaoLuCompact.IsCompact.{1,1,0} ((gradedDerivedEquivalence (k := k)).functor.obj V)) :
    MaoLuCompact.IsCompact.{1,0,0} V := by
  let E := gradedDerivedEquivalence (k := k)
  letI : E.symm.functor.Additive := gradedDerived_inverse_additive
  have h := MaoLuTiltingAction.compact_map_equivalence E.symm hV
  exact MaoLuCompact.isCompact_of_iso (E.unitIso.app V).symm h

theorem compact_field_homology_basis_finite (K : CochainComplex (ModuleCat.{0} k) ℤ)
    (hK : MaoLuCompact.IsCompact.{1,1,0} ((DerivedCategory.Q (C := ModuleCat k)).obj K)) :
    Finite (Σ i : ℤ, Module.Free.ChooseBasisIndex k (K.homology i)) := by
  have hH := MaoLuCompact.isCompact_of_iso (gradedDerivedHomologyIso K).symm hK
  exact compact_graded_basis_finite (fun i => K.homology i) (compact_graded_of_derived_image _ hH)

/-- True compactness in the entire field derived category supplies finite rank
bases for all actual cohomology groups and finite degree support. -/
theorem compact_field_cohomology_finite (K : CochainComplex (ModuleCat.{0} k) ℤ)
    (hK : MaoLuCompact.IsCompact.{1,1,0} ((DerivedCategory.Q (C := ModuleCat k)).obj K)) :
    ∃ r : ℤ→ℕ, Nonempty (∀ i : ℤ, Basis (Fin (r i)) k (K.homology i)) ∧
      Set.Finite (Function.support r) := by
  letI := compact_field_homology_basis_finite K hK
  exact ⟨fun i => Module.finrank k (K.homology i),
    ⟨finiteGradedBasis (fun i => K.homology i)⟩,finite_graded_rank_support (fun i => K.homology i)⟩

theorem compact_field_finite_model (K : CochainComplex (ModuleCat.{0} k) ℤ)
    (hK : MaoLuCompact.IsCompact.{1,1,0} ((DerivedCategory.Q (C := ModuleCat k)).obj K)) :
    ∃ (L : CochainComplex (ModuleCat.{0} k) ℤ) (r : ℤ→ℕ)
      (_ : ∀ i : ℤ, Basis (Fin (r i)) k (L.X i)), Set.Finite (Function.support r) ∧
        Nonempty (HomotopyEquiv L K) := by
  obtain ⟨r,⟨b⟩,hr⟩ := compact_field_cohomology_finite K hK
  exact ⟨homologyComplex K,r,b,hr,⟨homologyModelHomotopyEquiv K⟩⟩

theorem every_compact_field_finite_model (X : DerivedCategory (ModuleCat.{0} k))
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    ∃ (L : CochainComplex (ModuleCat.{0} k) ℤ) (r : ℤ→ℕ)
      (_ : ∀ i : ℤ, Basis (Fin (r i)) k (L.X i)), Set.Finite (Function.support r) ∧
        Nonempty ((DerivedCategory.Q (C := ModuleCat k)).obj L≅X) := by
  let E := gradedDerivedEquivalence (k := k)
  let V := E.inverse.obj X
  have hVimg := MaoLuCompact.isCompact_of_iso (E.counitIso.app X).symm hX
  have hV := compact_graded_of_derived_image V hVimg
  obtain ⟨r,⟨b⟩,hr⟩ := compact_graded_finite_model V hV
  refine ⟨zeroComplex V,r,b,hr,⟨?_⟩⟩
  exact ((DerivedCategory.quotientCompQhIso (ModuleCat k)).app (zeroComplex V)).symm≪≫E.counitIso.app X

end
end MaoLuFieldModels
