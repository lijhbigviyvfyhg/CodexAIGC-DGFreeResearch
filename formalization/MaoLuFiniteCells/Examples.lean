import MaoLuFiniteCells.TruncatedTiltingNormalForm
import MaoLuFiniteCells.OrdinaryExactEquivalence

namespace MaoLuFiniteCells.Examples
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuBimod
noncomputable section
local instance finiteCellsExamplesDerivedCategory (T : Type) [CommRing T] : HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _

def rational_DG_retract3 (X : Derived (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_DG_finiteCell_retract (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) X hX

def rational_ordinary_retract3 (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated ℚ 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_ordinary_finiteFree_retract (R := ℚ) X hX

def rational_compact_model3 (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated ℚ 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  truncated3_every_compact_finite_model ℚ X hX

def rational_tilting_normal_form3 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) P) :=
  truncated3_tilting_DG_normal_form P hP

def rational_exact_equivalence3  :=
  exactOrdinaryEquivalence (R := ℚ) (S := (MaoLuExt.Truncated ℚ 3))

def rational_signed_cone3 (M N : LeftModule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3))) (f : M⟶N) :=
  signedOrdinaryTriangleIso f

def rational_DG_retract4 (X : Derived (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_DG_finiteCell_retract (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) X hX

def rational_ordinary_retract4 (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated ℚ 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_ordinary_finiteFree_retract (R := ℚ) X hX

def rational_compact_model4 (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated ℚ 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  truncated4_every_compact_finite_model ℚ X hX

def rational_tilting_normal_form4 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) P) :=
  truncated4_tilting_DG_normal_form P hP

def rational_exact_equivalence4  :=
  exactOrdinaryEquivalence (R := ℚ) (S := (MaoLuExt.Truncated ℚ 4))

def rational_signed_cone4 (M N : LeftModule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4))) (f : M⟶N) :=
  signedOrdinaryTriangleIso f

def paper_DG_retract3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (constantAlgebra (R := K) (MaoLuExt.Truncated K 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_DG_finiteCell_retract (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) X hX

def paper_ordinary_retract3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated K 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_ordinary_finiteFree_retract (R := K) X hX

def paper_compact_model3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated K 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  truncated3_every_compact_finite_model K X hX

def paper_tilting_normal_form3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) P) :=
  truncated3_tilting_DG_normal_form P hP

def paper_exact_equivalence3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  exactOrdinaryEquivalence (R := K) (S := (MaoLuExt.Truncated K 3))

def paper_signed_cone3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (M N : LeftModule (constantAlgebra (R := K) (MaoLuExt.Truncated K 3))) (f : M⟶N) :=
  signedOrdinaryTriangleIso f

def paper_DG_retract4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (constantAlgebra (R := K) (MaoLuExt.Truncated K 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_DG_finiteCell_retract (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) X hX

def paper_ordinary_retract4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated K 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_ordinary_finiteFree_retract (R := K) X hX

def paper_compact_model4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated K 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  truncated4_every_compact_finite_model K X hX

def paper_tilting_normal_form4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) P) :=
  truncated4_tilting_DG_normal_form P hP

def paper_exact_equivalence4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  exactOrdinaryEquivalence (R := K) (S := (MaoLuExt.Truncated K 4))

def paper_signed_cone4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (M N : LeftModule (constantAlgebra (R := K) (MaoLuExt.Truncated K 4))) (f : M⟶N) :=
  signedOrdinaryTriangleIso f

def characteristic2_DG_retract3 (X : Derived (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_DG_finiteCell_retract (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) X hX

def characteristic2_ordinary_retract3 (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_ordinary_finiteFree_retract (R := (ZMod 2)) X hX

def characteristic2_compact_model3 (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  truncated3_every_compact_finite_model (ZMod 2) X hX

def characteristic2_tilting_normal_form3 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) P) :=
  truncated3_tilting_DG_normal_form P hP

def characteristic2_exact_equivalence3  :=
  exactOrdinaryEquivalence (R := (ZMod 2)) (S := (MaoLuExt.Truncated (ZMod 2) 3))

def characteristic2_signed_cone3 (M N : LeftModule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3))) (f : M⟶N) :=
  signedOrdinaryTriangleIso f

def characteristic2_DG_retract4 (X : Derived (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_DG_finiteCell_retract (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) X hX

def characteristic2_ordinary_retract4 (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_ordinary_finiteFree_retract (R := (ZMod 2)) X hX

def characteristic2_compact_model4 (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated (ZMod 2) 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  truncated4_every_compact_finite_model (ZMod 2) X hX

def characteristic2_tilting_normal_form4 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) P) :=
  truncated4_tilting_DG_normal_form P hP

def characteristic2_exact_equivalence4  :=
  exactOrdinaryEquivalence (R := (ZMod 2)) (S := (MaoLuExt.Truncated (ZMod 2) 4))

def characteristic2_signed_cone4 (M N : LeftModule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4))) (f : M⟶N) :=
  signedOrdinaryTriangleIso f

def integer_DG_retract3 (X : Derived (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_DG_finiteCell_retract (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 3)) X hX

def integer_ordinary_retract3 (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated ℤ 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_ordinary_finiteFree_retract (R := ℤ) X hX

def integer_exact_equivalence3  :=
  exactOrdinaryEquivalence (R := ℤ) (S := (MaoLuExt.Truncated ℤ 3))

def integer_signed_cone3 (M N : LeftModule (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 3))) (f : M⟶N) :=
  signedOrdinaryTriangleIso f

def integer_DG_retract4 (X : Derived (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_DG_finiteCell_retract (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 4)) X hX

def integer_ordinary_retract4 (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated ℤ 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :=
  every_compact_ordinary_finiteFree_retract (R := ℤ) X hX

def integer_exact_equivalence4  :=
  exactOrdinaryEquivalence (R := ℤ) (S := (MaoLuExt.Truncated ℤ 4))

def integer_signed_cone4 (M N : LeftModule (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 4))) (f : M⟶N) :=
  signedOrdinaryTriangleIso f

end
end MaoLuFiniteCells.Examples
