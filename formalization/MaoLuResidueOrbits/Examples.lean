import MaoLuResidueOrbits.UniqueShift
import MaoLuResidueOrbits.FiniteAction
namespace MaoLuResidueOrbits.Examples
open CategoryTheory CategoryTheory.Limits DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuFiniteCohomology MaoLuExactModels MaoLuKoszulFunctors
noncomputable section
def rational_orbit1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicOriginalResidueShift1 ℚ x

def rational_unique1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicOriginalResidueShiftUnique1 ℚ x

def rational_index1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicResidueShiftIndex1 ℚ x

def rational_indexSpec1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicResidueShiftIndex1_spec ℚ x

def rational_finiteRestriction1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicFiniteRestriction (dgAlgebra (data1 ℚ)) x

def rational_perfectExt1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicPerfectExtEquivalence1 ℚ x

def rational_rigidNormal1 (X : Derived (dgAlgebra (data1 ℚ))) (hX : finiteCohomology (dgAlgebra (data1 ℚ)) X) (hne : ¬ IsZero X) (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧)) (hcomm : CommutativeEnd X)  :=
  originalRigidFiniteNormalForm1 ℚ X hX hne hrig hcomm

def rational_orbit2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  dpicOriginalResidueShift2 ℚ x

def rational_unique2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  dpicOriginalResidueShiftUnique2 ℚ x

def rational_index2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  dpicResidueShiftIndex2 ℚ x

def rational_indexSpec2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  dpicResidueShiftIndex2_spec ℚ x

def rational_finiteRestriction2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  dpicFiniteRestriction (dgAlgebra (data2 ℚ)) x

def rational_perfectExt2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  dpicPerfectExtEquivalence2 ℚ x

def rational_rigidNormal2 (X : Derived (dgAlgebra (data2 ℚ))) (hX : finiteCohomology (dgAlgebra (data2 ℚ)) X) (hne : ¬ IsZero X) (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧)) (hcomm : CommutativeEnd X)  :=
  originalRigidFiniteNormalForm2 ℚ X hX hne hrig hcomm

def rational_residue2End  :=
  originalResidue2EndRingEquiv ℚ

def rational_compactCubic (X : Derived (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hne : ¬ IsZero X) (hneg : NoNegativeSelfHom X) (hcomm : CommutativeEnd X)  :=
  truncated3_compact_DG_normal_form ℚ X hX hne hneg hcomm

def rational_finiteHom1 (X Y : Derived (dgAlgebra (data1 ℚ))) (hX : finiteCohomology (dgAlgebra (data1 ℚ)) X) (hY : finiteCohomology (dgAlgebra (data1 ℚ)) Y)  :=
  finiteKoszulHomEquiv1 ℚ X Y hX hY

def rational_reflectIso2 (X Y : Derived (dgAlgebra (data2 ℚ))) (hX : finiteCohomology (dgAlgebra (data2 ℚ)) X) (hY : finiteCohomology (dgAlgebra (data2 ℚ)) Y) (e : (koszulHomFunctor2 ℚ).obj (Opposite.op X) ≅ (koszulHomFunctor2 ℚ).obj (Opposite.op Y))  :=
  finiteKoszulReflectIso2 ℚ X Y hX hY e

def paper_orbit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicOriginalResidueShift1 K x

def paper_unique1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicOriginalResidueShiftUnique1 K x

def paper_index1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicResidueShiftIndex1 K x

def paper_indexSpec1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicResidueShiftIndex1_spec K x

def paper_finiteRestriction1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicFiniteRestriction (dgAlgebra (data1 K)) x

def paper_perfectExt1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicPerfectExtEquivalence1 K x

def paper_rigidNormal1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data1 K))) (hX : finiteCohomology (dgAlgebra (data1 K)) X) (hne : ¬ IsZero X) (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧)) (hcomm : CommutativeEnd X)  :=
  originalRigidFiniteNormalForm1 K X hX hne hrig hcomm

def paper_orbit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  dpicOriginalResidueShift2 K x

def paper_unique2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  dpicOriginalResidueShiftUnique2 K x

def paper_index2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  dpicResidueShiftIndex2 K x

def paper_indexSpec2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  dpicResidueShiftIndex2_spec K x

def paper_finiteRestriction2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  dpicFiniteRestriction (dgAlgebra (data2 K)) x

def paper_perfectExt2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  dpicPerfectExtEquivalence2 K x

def paper_rigidNormal2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data2 K))) (hX : finiteCohomology (dgAlgebra (data2 K)) X) (hne : ¬ IsZero X) (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧)) (hcomm : CommutativeEnd X)  :=
  originalRigidFiniteNormalForm2 K X hX hne hrig hcomm

def paper_residue2End (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalResidue2EndRingEquiv K

def paper_compactCubic (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (constantAlgebra (R := K) (Truncated K 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hne : ¬ IsZero X) (hneg : NoNegativeSelfHom X) (hcomm : CommutativeEnd X)  :=
  truncated3_compact_DG_normal_form K X hX hne hneg hcomm

def paper_finiteHom1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X Y : Derived (dgAlgebra (data1 K))) (hX : finiteCohomology (dgAlgebra (data1 K)) X) (hY : finiteCohomology (dgAlgebra (data1 K)) Y)  :=
  finiteKoszulHomEquiv1 K X Y hX hY

def paper_reflectIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X Y : Derived (dgAlgebra (data2 K))) (hX : finiteCohomology (dgAlgebra (data2 K)) X) (hY : finiteCohomology (dgAlgebra (data2 K)) Y) (e : (koszulHomFunctor2 K).obj (Opposite.op X) ≅ (koszulHomFunctor2 K).obj (Opposite.op Y))  :=
  finiteKoszulReflectIso2 K X Y hX hY e

def characteristic2_orbit1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicOriginalResidueShift1 (ZMod 2) x

def characteristic2_unique1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicOriginalResidueShiftUnique1 (ZMod 2) x

def characteristic2_index1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicResidueShiftIndex1 (ZMod 2) x

def characteristic2_indexSpec1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicResidueShiftIndex1_spec (ZMod 2) x

def characteristic2_finiteRestriction1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicFiniteRestriction (dgAlgebra (data1 (ZMod 2))) x

def characteristic2_perfectExt1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicPerfectExtEquivalence1 (ZMod 2) x

def characteristic2_rigidNormal1 (X : Derived (dgAlgebra (data1 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data1 (ZMod 2))) X) (hne : ¬ IsZero X) (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧)) (hcomm : CommutativeEnd X)  :=
  originalRigidFiniteNormalForm1 (ZMod 2) X hX hne hrig hcomm

def characteristic2_orbit2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  dpicOriginalResidueShift2 (ZMod 2) x

def characteristic2_unique2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  dpicOriginalResidueShiftUnique2 (ZMod 2) x

def characteristic2_index2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  dpicResidueShiftIndex2 (ZMod 2) x

def characteristic2_indexSpec2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  dpicResidueShiftIndex2_spec (ZMod 2) x

def characteristic2_finiteRestriction2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  dpicFiniteRestriction (dgAlgebra (data2 (ZMod 2))) x

def characteristic2_perfectExt2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  dpicPerfectExtEquivalence2 (ZMod 2) x

def characteristic2_rigidNormal2 (X : Derived (dgAlgebra (data2 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data2 (ZMod 2))) X) (hne : ¬ IsZero X) (hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (X ⟶ X⟦n⟧)) (hcomm : CommutativeEnd X)  :=
  originalRigidFiniteNormalForm2 (ZMod 2) X hX hne hrig hcomm

def characteristic2_residue2End  :=
  originalResidue2EndRingEquiv (ZMod 2)

def characteristic2_compactCubic (X : Derived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) (hne : ¬ IsZero X) (hneg : NoNegativeSelfHom X) (hcomm : CommutativeEnd X)  :=
  truncated3_compact_DG_normal_form (ZMod 2) X hX hne hneg hcomm

def characteristic2_finiteHom1 (X Y : Derived (dgAlgebra (data1 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data1 (ZMod 2))) X) (hY : finiteCohomology (dgAlgebra (data1 (ZMod 2))) Y)  :=
  finiteKoszulHomEquiv1 (ZMod 2) X Y hX hY

def characteristic2_reflectIso2 (X Y : Derived (dgAlgebra (data2 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data2 (ZMod 2))) X) (hY : finiteCohomology (dgAlgebra (data2 (ZMod 2))) Y) (e : (koszulHomFunctor2 (ZMod 2)).obj (Opposite.op X) ≅ (koszulHomFunctor2 (ZMod 2)).obj (Opposite.op Y))  :=
  finiteKoszulReflectIso2 (ZMod 2) X Y hX hY e

end
end MaoLuResidueOrbits.Examples
