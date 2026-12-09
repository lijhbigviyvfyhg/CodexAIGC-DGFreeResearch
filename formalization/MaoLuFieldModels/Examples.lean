import MaoLuFieldModels.CompactDerived

namespace MaoLuFieldModels.Examples
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
noncomputable section
local instance fieldExamplesDerivedCategory (T : Type) [CommRing T] : HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _

def rational_homology_model (L : CochainComplex (ModuleCat.{0} ℚ) ℤ) :=
  homologyModelHomotopyEquiv L

def rational_strict_retract (L : CochainComplex (ModuleCat.{0} ℚ) ℤ) :=
  homologyModel_hom_inv L

def rational_graded_model (L : CochainComplex (ModuleCat.{0} ℚ) ℤ) :=
  gradedDerivedHomologyIso L

def rational_finite_cohomology (L : CochainComplex (ModuleCat.{0} ℚ) ℤ) (hL : MaoLuCompact.IsCompact.{1,1,0} ((DerivedCategory.Q (C := ModuleCat.{0} ℚ)).obj L)) :=
  compact_field_cohomology_finite L hL

def rational_finite_model (L : CochainComplex (ModuleCat.{0} ℚ) ℤ) (hL : MaoLuCompact.IsCompact.{1,1,0} ((DerivedCategory.Q (C := ModuleCat.{0} ℚ)).obj L)) :=
  compact_field_finite_model L hL

def rational_actual_derived_model (X : DerivedCategory (ModuleCat.{0} ℚ)) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_field_finite_model X hX

def rational_quasiIso_homotopy (L M : CochainComplex (ModuleCat.{0} ℚ) ℤ) (f : L⟶M) [QuasiIso f] :=
  fieldQuasiIsoHomotopyEquiv f

def rational_compact_basis (V : GradedObject ℤ (ModuleCat.{0} ℚ)) (hV : MaoLuCompact.IsCompact.{1,0,0} V) :=
  compact_graded_basis_finite V hV

def rational_basis_coproduct (V : GradedObject ℤ (ModuleCat.{0} ℚ)) :=
  gradedBasisCofanIsColimit V

def paper_homology_model (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} K) ℤ) :=
  homologyModelHomotopyEquiv L

def paper_strict_retract (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} K) ℤ) :=
  homologyModel_hom_inv L

def paper_graded_model (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} K) ℤ) :=
  gradedDerivedHomologyIso L

def paper_finite_cohomology (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} K) ℤ) (hL : MaoLuCompact.IsCompact.{1,1,0} ((DerivedCategory.Q (C := ModuleCat.{0} K)).obj L)) :=
  compact_field_cohomology_finite L hL

def paper_finite_model (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L : CochainComplex (ModuleCat.{0} K) ℤ) (hL : MaoLuCompact.IsCompact.{1,1,0} ((DerivedCategory.Q (C := ModuleCat.{0} K)).obj L)) :=
  compact_field_finite_model L hL

def paper_actual_derived_model (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : DerivedCategory (ModuleCat.{0} K)) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_field_finite_model X hX

def paper_quasiIso_homotopy (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (L M : CochainComplex (ModuleCat.{0} K) ℤ) (f : L⟶M) [QuasiIso f] :=
  fieldQuasiIsoHomotopyEquiv f

def paper_compact_basis (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (V : GradedObject ℤ (ModuleCat.{0} K)) (hV : MaoLuCompact.IsCompact.{1,0,0} V) :=
  compact_graded_basis_finite V hV

def paper_basis_coproduct (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (V : GradedObject ℤ (ModuleCat.{0} K)) :=
  gradedBasisCofanIsColimit V

def characteristic2_homology_model (L : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ) :=
  homologyModelHomotopyEquiv L

def characteristic2_strict_retract (L : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ) :=
  homologyModel_hom_inv L

def characteristic2_graded_model (L : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ) :=
  gradedDerivedHomologyIso L

def characteristic2_finite_cohomology (L : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ) (hL : MaoLuCompact.IsCompact.{1,1,0} ((DerivedCategory.Q (C := ModuleCat.{0} (ZMod 2))).obj L)) :=
  compact_field_cohomology_finite L hL

def characteristic2_finite_model (L : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ) (hL : MaoLuCompact.IsCompact.{1,1,0} ((DerivedCategory.Q (C := ModuleCat.{0} (ZMod 2))).obj L)) :=
  compact_field_finite_model L hL

def characteristic2_actual_derived_model (X : DerivedCategory (ModuleCat.{0} (ZMod 2))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_field_finite_model X hX

def characteristic2_quasiIso_homotopy (L M : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ) (f : L⟶M) [QuasiIso f] :=
  fieldQuasiIsoHomotopyEquiv f

def characteristic2_compact_basis (V : GradedObject ℤ (ModuleCat.{0} (ZMod 2))) (hV : MaoLuCompact.IsCompact.{1,0,0} V) :=
  compact_graded_basis_finite V hV

def characteristic2_basis_coproduct (V : GradedObject ℤ (ModuleCat.{0} (ZMod 2))) :=
  gradedBasisCofanIsColimit V

end
end MaoLuFieldModels.Examples
