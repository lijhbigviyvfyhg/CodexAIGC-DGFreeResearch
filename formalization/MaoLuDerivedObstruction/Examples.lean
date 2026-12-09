import MaoLuDerivedObstruction.PaperCounterexample
namespace MaoLuDerivedObstruction.Examples
open CategoryTheory CategoryTheory.Limits DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuFiniteCohomology MaoLuExactModels
noncomputable section
def rational_truncatedNoniso  :=
  truncated3_not_ringEquiv_truncated4 ℚ

def rational_nilpotentCube (x : Truncated ℚ 3) (hx : IsNilpotent x)  :=
  truncated3_nilpotent_cube_zero ℚ x hx

def rational_residueEnd  :=
  originalResidue1EndRingEquiv ℚ

def rational_residueRigid (n : ℤ) (hn : n ≠ 0)  :=
  originalResidue1_rigid ℚ n hn

def rational_residueNonzero  :=
  originalResidue1_not_isZero ℚ

def rational_residueEndComm  :=
  originalResidue1_commutativeEnd ℚ

def rational_koszulHom (X Y : Derived (dgAlgebra (data2 ℚ))) (hX : finiteCohomology (dgAlgebra (data2 ℚ)) X) (hY : finiteCohomology (dgAlgebra (data2 ℚ)) Y)  :=
  finiteKoszulHomEquiv2 ℚ X Y hX hY

def rational_koszulNormal (X : Derived (dgAlgebra (data2 ℚ))) (hX : finiteCohomology (dgAlgebra (data2 ℚ)) X) (hne : ¬ IsZero X) (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧)) (hcomm : CommutativeEnd X)  :=
  finiteKoszul2_normal_form ℚ X hX hne hrig hcomm

def rational_compactNormal (X : Derived (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hne : ¬ IsZero X) (hneg : NoNegativeSelfHom X) (hcomm : CommutativeEnd X)  :=
  truncated4_compact_DG_normal_form ℚ X hX hne hneg hcomm

def rational_projectiveHom (P N : LeftModule (dgAlgebra (data2 ℚ))) (hP : IsKProjective P) (n : ℤ)  :=
  projectiveStrictDerivedCohomologyEquiv (dgAlgebra (data2 ℚ)) P N hP n

def paper_truncatedNoniso (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  truncated3_not_ringEquiv_truncated4 K

def paper_nilpotentCube (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Truncated K 3) (hx : IsNilpotent x)  :=
  truncated3_nilpotent_cube_zero K x hx

def paper_residueEnd (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalResidue1EndRingEquiv K

def paper_residueRigid (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℤ) (hn : n ≠ 0)  :=
  originalResidue1_rigid K n hn

def paper_residueNonzero (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalResidue1_not_isZero K

def paper_residueEndComm (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalResidue1_commutativeEnd K

def paper_koszulHom (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X Y : Derived (dgAlgebra (data2 K))) (hX : finiteCohomology (dgAlgebra (data2 K)) X) (hY : finiteCohomology (dgAlgebra (data2 K)) Y)  :=
  finiteKoszulHomEquiv2 K X Y hX hY

def paper_koszulNormal (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data2 K))) (hX : finiteCohomology (dgAlgebra (data2 K)) X) (hne : ¬ IsZero X) (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧)) (hcomm : CommutativeEnd X)  :=
  finiteKoszul2_normal_form K X hX hne hrig hcomm

def paper_compactNormal (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (constantAlgebra (R := K) (Truncated K 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hne : ¬ IsZero X) (hneg : NoNegativeSelfHom X) (hcomm : CommutativeEnd X)  :=
  truncated4_compact_DG_normal_form K X hX hne hneg hcomm

def paper_projectiveHom (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P N : LeftModule (dgAlgebra (data2 K))) (hP : IsKProjective P) (n : ℤ)  :=
  projectiveStrictDerivedCohomologyEquiv (dgAlgebra (data2 K)) P N hP n

def characteristic2_truncatedNoniso  :=
  truncated3_not_ringEquiv_truncated4 (ZMod 2)

def characteristic2_nilpotentCube (x : Truncated (ZMod 2) 3) (hx : IsNilpotent x)  :=
  truncated3_nilpotent_cube_zero (ZMod 2) x hx

def characteristic2_residueEnd  :=
  originalResidue1EndRingEquiv (ZMod 2)

def characteristic2_residueRigid (n : ℤ) (hn : n ≠ 0)  :=
  originalResidue1_rigid (ZMod 2) n hn

def characteristic2_residueNonzero  :=
  originalResidue1_not_isZero (ZMod 2)

def characteristic2_residueEndComm  :=
  originalResidue1_commutativeEnd (ZMod 2)

def characteristic2_koszulHom (X Y : Derived (dgAlgebra (data2 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data2 (ZMod 2))) X) (hY : finiteCohomology (dgAlgebra (data2 (ZMod 2))) Y)  :=
  finiteKoszulHomEquiv2 (ZMod 2) X Y hX hY

def characteristic2_koszulNormal (X : Derived (dgAlgebra (data2 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data2 (ZMod 2))) X) (hne : ¬ IsZero X) (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧)) (hcomm : CommutativeEnd X)  :=
  finiteKoszul2_normal_form (ZMod 2) X hX hne hrig hcomm

def characteristic2_compactNormal (X : Derived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hne : ¬ IsZero X) (hneg : NoNegativeSelfHom X) (hcomm : CommutativeEnd X)  :=
  truncated4_compact_DG_normal_form (ZMod 2) X hX hne hneg hcomm

def characteristic2_projectiveHom (P N : LeftModule (dgAlgebra (data2 (ZMod 2)))) (hP : IsKProjective P) (n : ℤ)  :=
  projectiveStrictDerivedCohomologyEquiv (dgAlgebra (data2 (ZMod 2))) P N hP n

def paper_unconditionalNonequivalence (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  paper_derived_nonequivalence K

def paper_strongerNonequivalence (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  original_not_additiveShiftDerivedEquivalent K

def paper_fullCounterexample (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  paper_counterexample K

def paper_forcedRing (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (F : Derived (dgAlgebra (data1 K)) ≌ Derived (dgAlgebra (data2 K))) [F.functor.Additive] [F.functor.CommShift ℤ]  :=
  original_equivalence_forces_truncated_ringEquiv K F

def paper_standardTriangle (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (F : Derived (dgAlgebra (data1 K)) ≌ Derived (dgAlgebra (data2 K))) [F.functor.Additive] [F.functor.CommShift ℤ] [F.inverse.CommShift ℤ] [F.CommShift ℤ] [F.IsTriangulated]  :=
  paper_no_triangulated_equivalence K F

end
end MaoLuDerivedObstruction.Examples
