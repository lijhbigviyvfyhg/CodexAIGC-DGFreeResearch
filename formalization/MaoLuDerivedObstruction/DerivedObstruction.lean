import MaoLuDerivedObstruction.OriginalResidue
import MaoLuDerivedObstruction.FiniteKoszulImages
import MaoLuDerivedObstruction.TruncatedObstruction
import MaoLuRightActions.RegularEndRings

namespace MaoLuDerivedObstruction
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuKoszulFunctors
open MaoLuFiniteCohomology MaoLuFiniteHom MaoLuExactModels MaoLuRightActions
noncomputable section
variable (k : Type) [Field k] [IsAlgClosed k]

/-- An equivalence of the original derived categories would produce an
isomorphism of the actual cubic and quartic truncated rings. -/
theorem original_equivalence_forces_truncated_ringEquiv
    (F : Derived (dgAlgebra (data1 k)) ≌ Derived (dgAlgebra (data2 k)))
    [F.functor.Additive] [F.functor.CommShift ℤ] :
    Nonempty (Truncated k 3 ≃+* Truncated k 4) := by
  let Z := (toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))
  let Y := F.functor.obj Z
  let T := (koszulHomFunctor2 k).obj (Opposite.op Y)
  have hY : finiteCohomology (dgAlgebra (data2 k)) Y :=
    paper_residue_image_has_finiteCohomology k F
  have hne : ¬ CategoryTheory.Limits.IsZero Y :=
    nonzero_map_equivalence F Z (originalResidue1_not_isZero k)
  have hcomm : CommutativeEnd Y :=
    commutativeEnd_map_equivalence F Z (originalResidue1_commutativeEnd k)
  have hrig : ∀ n : ℤ, n ≠ 0 → Subsingleton (Y ⟶ Y⟦n⟧) := by
    intro n hn
    exact (equiv_subsingleton_iff (shiftedHomEquivOfAdditiveEquivalence F Z Z n)).1
      (originalResidue1_rigid k n hn)
  obtain ⟨n, ⟨e⟩⟩ := finiteKoszul2_normal_form k Y hY hne hrig hcomm
  let eY : Truncated k 3 ≃+* End Y :=
    (originalResidue1EndRingEquiv k).trans (endomorphismRingEquiv F Z)
  let eT3 : Truncated k 3 ≃+* End T :=
    (RingEquiv.toOpposite (Truncated k 3)).trans
      ((RingEquiv.op eY).trans (finiteKoszulEndRingEquiv2 k Y hY))
  let E4 := constantAlgebra (R := k) (Truncated k 4)
  let G4 := (toDerived E4).obj (regularModule E4)
  let eT4 : Truncated k 4 ≃+* End T :=
    (DGRegularEndEquiv (R := k) (S := Truncated k 4)).trans
      ((functorEndRingEquiv (shiftFunctor (Derived E4) n) G4).trans
        (isoEndRingEquiv e.symm))
  exact ⟨eT3.trans eT4.symm⟩

theorem original_no_additive_shift_equivalence
    (F : Derived (dgAlgebra (data1 k)) ≌ Derived (dgAlgebra (data2 k)))
    [F.functor.Additive] [F.functor.CommShift ℤ] : False :=
  truncated3_not_ringEquiv_truncated4 k (original_equivalence_forces_truncated_ringEquiv k F)

/-- This transparent predicate includes every triangulated equivalence:
it asks only for an actual equivalence, additivity and coherent integer shifts. -/
def AdditiveShiftDerivedEquivalent : Prop :=
  ∃ F : Derived (dgAlgebra (data1 k)) ≌ Derived (dgAlgebra (data2 k)),
    F.functor.Additive ∧ Nonempty (F.functor.CommShift ℤ)

theorem original_not_additiveShiftDerivedEquivalent : ¬ AdditiveShiftDerivedEquivalent k := by
  rintro ⟨F,hadd,⟨hshift⟩⟩
  letI := hadd
  letI := hshift
  exact original_no_additive_shift_equivalence k F

theorem paper_derived_nonequivalence [CharZero k] : ¬ AdditiveShiftDerivedEquivalent k :=
  original_not_additiveShiftDerivedEquivalent k

/-- In particular, no triangulated equivalence in mathlib's standard sense exists. -/
theorem paper_no_triangulated_equivalence [CharZero k]
    (F : Derived (dgAlgebra (data1 k)) ≌ Derived (dgAlgebra (data2 k)))
    [F.functor.Additive] [F.functor.CommShift ℤ] [F.inverse.CommShift ℤ]
    [F.CommShift ℤ] [F.IsTriangulated] : False :=
  original_no_additive_shift_equivalence k F

end
end MaoLuDerivedObstruction
