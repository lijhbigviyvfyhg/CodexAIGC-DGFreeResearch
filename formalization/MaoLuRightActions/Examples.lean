import MaoLuRightActions.DerivedConcentratedModels
import MaoLuRightActions.EndomGraphComposition
import MaoLuRightActions.EndomGraphRigidity
import MaoLuRightActions.RegularScalarDerived
import MaoLuRightActions.DerivedRightScalarComparison

namespace MaoLuRightActions.Examples
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuBimod MaoLuQuasiIsoPicard
noncomputable section
local instance rightActionsExamplesDerived (T : Type) [CommRing T] : HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _

def rational_cohomology_action3 (P : Bimod (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) ((toDerivedBimodule _ _).obj P)) :=
  truncated3_tilting_rightCohomologyModel P hP

def rational_strict_concentrated3 (P : Bimod (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) ((toDerivedBimodule _ _).obj P)) :=
  truncated3_tilting_concentratedModel P hP

def rational_derived_concentrated3 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) P) :=
  truncated3_every_tilting_concentratedModel P hP

def rational_graph_composition3 (f g : (MaoLuExt.Truncated ℚ 3)→ₐ[ℚ](MaoLuExt.Truncated ℚ 3)) :=
  derivedGraphCompositionIso (constantAlgebraMap f) (constantAlgebraMap g)

def rational_regular_scalar3  :=
  derivedScalarRingHom_regular_bijective (R := ℚ) (S := (MaoLuExt.Truncated ℚ 3))

def rational_graph_rigidity3 (f g : (MaoLuExt.Truncated ℚ 3)→ₐ[ℚ](MaoLuExt.Truncated ℚ 3)) (e : (toDerivedBimodule _ _).obj (graph (constantAlgebraMap f))≅(toDerivedBimodule _ _).obj (graph (constantAlgebraMap g))) :=
  algebraEnd_eq_of_derivedGraphIso f g e

def rational_derived_right_action3 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3))) :=
  derivedRightScalarRingHom P

def rational_cohomology_action4 (P : Bimod (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) ((toDerivedBimodule _ _).obj P)) :=
  truncated4_tilting_rightCohomologyModel P hP

def rational_strict_concentrated4 (P : Bimod (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) ((toDerivedBimodule _ _).obj P)) :=
  truncated4_tilting_concentratedModel P hP

def rational_derived_concentrated4 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) P) :=
  truncated4_every_tilting_concentratedModel P hP

def rational_graph_composition4 (f g : (MaoLuExt.Truncated ℚ 4)→ₐ[ℚ](MaoLuExt.Truncated ℚ 4)) :=
  derivedGraphCompositionIso (constantAlgebraMap f) (constantAlgebraMap g)

def rational_regular_scalar4  :=
  derivedScalarRingHom_regular_bijective (R := ℚ) (S := (MaoLuExt.Truncated ℚ 4))

def rational_graph_rigidity4 (f g : (MaoLuExt.Truncated ℚ 4)→ₐ[ℚ](MaoLuExt.Truncated ℚ 4)) (e : (toDerivedBimodule _ _).obj (graph (constantAlgebraMap f))≅(toDerivedBimodule _ _).obj (graph (constantAlgebraMap g))) :=
  algebraEnd_eq_of_derivedGraphIso f g e

def rational_derived_right_action4 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4))) :=
  derivedRightScalarRingHom P

def paper_cohomology_action3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : Bimod (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) ((toDerivedBimodule _ _).obj P)) :=
  truncated3_tilting_rightCohomologyModel P hP

def paper_strict_concentrated3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : Bimod (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) ((toDerivedBimodule _ _).obj P)) :=
  truncated3_tilting_concentratedModel P hP

def paper_derived_concentrated3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) P) :=
  truncated3_every_tilting_concentratedModel P hP

def paper_graph_composition3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f g : (MaoLuExt.Truncated K 3)→ₐ[K](MaoLuExt.Truncated K 3)) :=
  derivedGraphCompositionIso (constantAlgebraMap f) (constantAlgebraMap g)

def paper_regular_scalar3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  derivedScalarRingHom_regular_bijective (R := K) (S := (MaoLuExt.Truncated K 3))

def paper_graph_rigidity3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f g : (MaoLuExt.Truncated K 3)→ₐ[K](MaoLuExt.Truncated K 3)) (e : (toDerivedBimodule _ _).obj (graph (constantAlgebraMap f))≅(toDerivedBimodule _ _).obj (graph (constantAlgebraMap g))) :=
  algebraEnd_eq_of_derivedGraphIso f g e

def paper_derived_right_action3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 3))) :=
  derivedRightScalarRingHom P

def paper_cohomology_action4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : Bimod (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) ((toDerivedBimodule _ _).obj P)) :=
  truncated4_tilting_rightCohomologyModel P hP

def paper_strict_concentrated4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : Bimod (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) ((toDerivedBimodule _ _).obj P)) :=
  truncated4_tilting_concentratedModel P hP

def paper_derived_concentrated4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) P) :=
  truncated4_every_tilting_concentratedModel P hP

def paper_graph_composition4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f g : (MaoLuExt.Truncated K 4)→ₐ[K](MaoLuExt.Truncated K 4)) :=
  derivedGraphCompositionIso (constantAlgebraMap f) (constantAlgebraMap g)

def paper_regular_scalar4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  derivedScalarRingHom_regular_bijective (R := K) (S := (MaoLuExt.Truncated K 4))

def paper_graph_rigidity4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f g : (MaoLuExt.Truncated K 4)→ₐ[K](MaoLuExt.Truncated K 4)) (e : (toDerivedBimodule _ _).obj (graph (constantAlgebraMap f))≅(toDerivedBimodule _ _).obj (graph (constantAlgebraMap g))) :=
  algebraEnd_eq_of_derivedGraphIso f g e

def paper_derived_right_action4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 4))) :=
  derivedRightScalarRingHom P

def characteristic2_cohomology_action3 (P : Bimod (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) ((toDerivedBimodule _ _).obj P)) :=
  truncated3_tilting_rightCohomologyModel P hP

def characteristic2_strict_concentrated3 (P : Bimod (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) ((toDerivedBimodule _ _).obj P)) :=
  truncated3_tilting_concentratedModel P hP

def characteristic2_derived_concentrated3 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) P) :=
  truncated3_every_tilting_concentratedModel P hP

def characteristic2_graph_composition3 (f g : (MaoLuExt.Truncated (ZMod 2) 3)→ₐ[(ZMod 2)](MaoLuExt.Truncated (ZMod 2) 3)) :=
  derivedGraphCompositionIso (constantAlgebraMap f) (constantAlgebraMap g)

def characteristic2_regular_scalar3  :=
  derivedScalarRingHom_regular_bijective (R := (ZMod 2)) (S := (MaoLuExt.Truncated (ZMod 2) 3))

def characteristic2_graph_rigidity3 (f g : (MaoLuExt.Truncated (ZMod 2) 3)→ₐ[(ZMod 2)](MaoLuExt.Truncated (ZMod 2) 3)) (e : (toDerivedBimodule _ _).obj (graph (constantAlgebraMap f))≅(toDerivedBimodule _ _).obj (graph (constantAlgebraMap g))) :=
  algebraEnd_eq_of_derivedGraphIso f g e

def characteristic2_derived_right_action3 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3))) :=
  derivedRightScalarRingHom P

def characteristic2_cohomology_action4 (P : Bimod (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) ((toDerivedBimodule _ _).obj P)) :=
  truncated4_tilting_rightCohomologyModel P hP

def characteristic2_strict_concentrated4 (P : Bimod (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) ((toDerivedBimodule _ _).obj P)) :=
  truncated4_tilting_concentratedModel P hP

def characteristic2_derived_concentrated4 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) P) :=
  truncated4_every_tilting_concentratedModel P hP

def characteristic2_graph_composition4 (f g : (MaoLuExt.Truncated (ZMod 2) 4)→ₐ[(ZMod 2)](MaoLuExt.Truncated (ZMod 2) 4)) :=
  derivedGraphCompositionIso (constantAlgebraMap f) (constantAlgebraMap g)

def characteristic2_regular_scalar4  :=
  derivedScalarRingHom_regular_bijective (R := (ZMod 2)) (S := (MaoLuExt.Truncated (ZMod 2) 4))

def characteristic2_graph_rigidity4 (f g : (MaoLuExt.Truncated (ZMod 2) 4)→ₐ[(ZMod 2)](MaoLuExt.Truncated (ZMod 2) 4)) (e : (toDerivedBimodule _ _).obj (graph (constantAlgebraMap f))≅(toDerivedBimodule _ _).obj (graph (constantAlgebraMap g))) :=
  algebraEnd_eq_of_derivedGraphIso f g e

def characteristic2_derived_right_action4 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4))) :=
  derivedRightScalarRingHom P

def integer_graph_rigidity3 (f g : (MaoLuExt.Truncated ℤ 3)→ₐ[ℤ](MaoLuExt.Truncated ℤ 3)) (e : (toDerivedBimodule _ _).obj (graph (constantAlgebraMap f))≅(toDerivedBimodule _ _).obj (graph (constantAlgebraMap g))) :=
  algebraEnd_eq_of_derivedGraphIso f g e

def integer_derived_right_action3 (P : DerivedBimodule (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 3)) (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 3))) :=
  derivedRightScalarRingHom P

def integer_recovery3 (P : Bimod (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 3)) (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 3))) :=
  originalOrdinaryBimoduleIso P

def integer_graph_rigidity4 (f g : (MaoLuExt.Truncated ℤ 4)→ₐ[ℤ](MaoLuExt.Truncated ℤ 4)) (e : (toDerivedBimodule _ _).obj (graph (constantAlgebraMap f))≅(toDerivedBimodule _ _).obj (graph (constantAlgebraMap g))) :=
  algebraEnd_eq_of_derivedGraphIso f g e

def integer_derived_right_action4 (P : DerivedBimodule (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 4)) (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 4))) :=
  derivedRightScalarRingHom P

def integer_recovery4 (P : Bimod (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 4)) (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 4))) :=
  originalOrdinaryBimoduleIso P

end
end MaoLuRightActions.Examples
