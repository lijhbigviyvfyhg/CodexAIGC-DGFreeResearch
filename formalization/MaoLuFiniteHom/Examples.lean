import MaoLuFiniteHom.PaperTransport
namespace MaoLuFiniteHom.Examples
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuFiniteCohomology
noncomputable section
local instance reflFunctor_linear (R : Type) [Field R] (A : DGAlgebra.Algebra R) :
    (CategoryTheory.Equivalence.refl : Derived A ≌ Derived A).functor.Linear R where
  map_smul := fun _ _ => rfl
def rational_regularCohomology1 (Y : Derived (dgAlgebra (data1 ℚ))) (n : ℤ)  :=
  regularDerivedCohomologyEquiv (dgAlgebra (data1 ℚ)) Y n

def rational_compactCriterion1 (Y : Derived (dgAlgebra (data1 ℚ)))  :=
  finiteCohomology_iff_compactTotalHom (dgAlgebra (data1 ℚ)) Y

def rational_regularScalars1  :=
  original_regular_scalar_bijective (data1 ℚ)

def rational_compactHomFinite1 (X Y : Derived (dgAlgebra (data1 ℚ))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hY : MaoLuCompact.IsCompact.{1,1,0} Y)  :=
  original_compact_hom_finite (data1 ℚ) X Y hX hY

def rational_linearIdentity1 (Y : Derived (dgAlgebra (data1 ℚ)))  :=
  finiteCohomology_linearEquivalence_iff (dgAlgebra (data1 ℚ)) (dgAlgebra (data1 ℚ)) (CategoryTheory.Equivalence.refl) Y

def rational_residueCompactProbe1 (X : Derived (dgAlgebra (data1 ℚ))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  finiteCohomology_compactTotalHom (dgAlgebra (data1 ℚ)) _ (originalResidue_finiteCohomology (data1 ℚ)) X hX

def rational_regularCohomology2 (Y : Derived (dgAlgebra (data2 ℚ))) (n : ℤ)  :=
  regularDerivedCohomologyEquiv (dgAlgebra (data2 ℚ)) Y n

def rational_compactCriterion2 (Y : Derived (dgAlgebra (data2 ℚ)))  :=
  finiteCohomology_iff_compactTotalHom (dgAlgebra (data2 ℚ)) Y

def rational_regularScalars2  :=
  original_regular_scalar_bijective (data2 ℚ)

def rational_compactHomFinite2 (X Y : Derived (dgAlgebra (data2 ℚ))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hY : MaoLuCompact.IsCompact.{1,1,0} Y)  :=
  original_compact_hom_finite (data2 ℚ) X Y hX hY

def rational_linearIdentity2 (Y : Derived (dgAlgebra (data2 ℚ)))  :=
  finiteCohomology_linearEquivalence_iff (dgAlgebra (data2 ℚ)) (dgAlgebra (data2 ℚ)) (CategoryTheory.Equivalence.refl) Y

def rational_residueCompactProbe2 (X : Derived (dgAlgebra (data2 ℚ))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  finiteCohomology_compactTotalHom (dgAlgebra (data2 ℚ)) _ (originalResidue_finiteCohomology (data2 ℚ)) X hX

def paper_regularCohomology1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Y : Derived (dgAlgebra (data1 K))) (n : ℤ)  :=
  regularDerivedCohomologyEquiv (dgAlgebra (data1 K)) Y n

def paper_compactCriterion1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Y : Derived (dgAlgebra (data1 K)))  :=
  finiteCohomology_iff_compactTotalHom (dgAlgebra (data1 K)) Y

def paper_regularScalars1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  original_regular_scalar_bijective (data1 K)

def paper_compactHomFinite1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X Y : Derived (dgAlgebra (data1 K))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hY : MaoLuCompact.IsCompact.{1,1,0} Y)  :=
  original_compact_hom_finite (data1 K) X Y hX hY

def paper_linearIdentity1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Y : Derived (dgAlgebra (data1 K)))  :=
  finiteCohomology_linearEquivalence_iff (dgAlgebra (data1 K)) (dgAlgebra (data1 K)) (CategoryTheory.Equivalence.refl) Y

def paper_residueCompactProbe1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data1 K))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  finiteCohomology_compactTotalHom (dgAlgebra (data1 K)) _ (originalResidue_finiteCohomology (data1 K)) X hX

def paper_regularCohomology2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Y : Derived (dgAlgebra (data2 K))) (n : ℤ)  :=
  regularDerivedCohomologyEquiv (dgAlgebra (data2 K)) Y n

def paper_compactCriterion2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Y : Derived (dgAlgebra (data2 K)))  :=
  finiteCohomology_iff_compactTotalHom (dgAlgebra (data2 K)) Y

def paper_regularScalars2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  original_regular_scalar_bijective (data2 K)

def paper_compactHomFinite2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X Y : Derived (dgAlgebra (data2 K))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hY : MaoLuCompact.IsCompact.{1,1,0} Y)  :=
  original_compact_hom_finite (data2 K) X Y hX hY

def paper_linearIdentity2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Y : Derived (dgAlgebra (data2 K)))  :=
  finiteCohomology_linearEquivalence_iff (dgAlgebra (data2 K)) (dgAlgebra (data2 K)) (CategoryTheory.Equivalence.refl) Y

def paper_residueCompactProbe2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data2 K))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  finiteCohomology_compactTotalHom (dgAlgebra (data2 K)) _ (originalResidue_finiteCohomology (data2 K)) X hX

def characteristic2_regularCohomology1 (Y : Derived (dgAlgebra (data1 (ZMod 2)))) (n : ℤ)  :=
  regularDerivedCohomologyEquiv (dgAlgebra (data1 (ZMod 2))) Y n

def characteristic2_compactCriterion1 (Y : Derived (dgAlgebra (data1 (ZMod 2))))  :=
  finiteCohomology_iff_compactTotalHom (dgAlgebra (data1 (ZMod 2))) Y

def characteristic2_regularScalars1  :=
  original_regular_scalar_bijective (data1 (ZMod 2))

def characteristic2_compactHomFinite1 (X Y : Derived (dgAlgebra (data1 (ZMod 2)))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hY : MaoLuCompact.IsCompact.{1,1,0} Y)  :=
  original_compact_hom_finite (data1 (ZMod 2)) X Y hX hY

def characteristic2_linearIdentity1 (Y : Derived (dgAlgebra (data1 (ZMod 2))))  :=
  finiteCohomology_linearEquivalence_iff (dgAlgebra (data1 (ZMod 2))) (dgAlgebra (data1 (ZMod 2))) (CategoryTheory.Equivalence.refl) Y

def characteristic2_residueCompactProbe1 (X : Derived (dgAlgebra (data1 (ZMod 2)))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  finiteCohomology_compactTotalHom (dgAlgebra (data1 (ZMod 2))) _ (originalResidue_finiteCohomology (data1 (ZMod 2))) X hX

def characteristic2_regularCohomology2 (Y : Derived (dgAlgebra (data2 (ZMod 2)))) (n : ℤ)  :=
  regularDerivedCohomologyEquiv (dgAlgebra (data2 (ZMod 2))) Y n

def characteristic2_compactCriterion2 (Y : Derived (dgAlgebra (data2 (ZMod 2))))  :=
  finiteCohomology_iff_compactTotalHom (dgAlgebra (data2 (ZMod 2))) Y

def characteristic2_regularScalars2  :=
  original_regular_scalar_bijective (data2 (ZMod 2))

def characteristic2_compactHomFinite2 (X Y : Derived (dgAlgebra (data2 (ZMod 2)))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hY : MaoLuCompact.IsCompact.{1,1,0} Y)  :=
  original_compact_hom_finite (data2 (ZMod 2)) X Y hX hY

def characteristic2_linearIdentity2 (Y : Derived (dgAlgebra (data2 (ZMod 2))))  :=
  finiteCohomology_linearEquivalence_iff (dgAlgebra (data2 (ZMod 2))) (dgAlgebra (data2 (ZMod 2))) (CategoryTheory.Equivalence.refl) Y

def characteristic2_residueCompactProbe2 (X : Derived (dgAlgebra (data2 (ZMod 2)))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  finiteCohomology_compactTotalHom (dgAlgebra (data2 (ZMod 2))) _ (originalResidue_finiteCohomology (data2 (ZMod 2))) X hX

def paper_generalDfdInvariance (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (F : Derived (dgAlgebra (data1 K)) ≌ Derived (dgAlgebra (data2 K))) [F.functor.Additive] [F.functor.CommShift ℤ] (Y : Derived (dgAlgebra (data1 K)))  :=
  original_finiteCohomology_equivalence_iff (data1 K) (data2 K) F Y

def paper_generalDfdRestriction (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (F : Derived (dgAlgebra (data1 K)) ≌ Derived (dgAlgebra (data2 K))) [F.functor.Additive] [F.functor.CommShift ℤ]  :=
  paperFiniteCohomologyRestriction K F

def paper_generalPerfectTransport (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (F : Derived (dgAlgebra (data1 K)) ≌ Derived (dgAlgebra (data2 K))) [F.functor.Additive] [F.functor.CommShift ℤ]  :=
  paperPerfectEquivalenceFromDerivedEquivalence K F

def paper_residueImage (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (F : Derived (dgAlgebra (data1 K)) ≌ Derived (dgAlgebra (data2 K))) [F.functor.Additive] [F.functor.CommShift ℤ]  :=
  paper_residue_image_has_finiteCohomology K F

end
end MaoLuFiniteHom.Examples
