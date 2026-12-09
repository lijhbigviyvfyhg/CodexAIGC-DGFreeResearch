import MaoLuKoszulBimodules.ResolutionOrdinary
import MaoLuKoszulBimodules.TransportElements
import MaoLuRightActions.OrdinaryBimodule

namespace MaoLuKoszulBimodules
open Module CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuBimod MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def resolutionExtModule (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    LeftModule (constantAlgebra (R := k) E) :=
  InternalModule.transport (resolutionConstantModule S φ) (resolutionRestrictedIso S φ)

def resolutionExtIso (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    resolutionConstantModule S φ≅resolutionExtModule S φ :=
  InternalModule.transportIso (resolutionConstantModule S φ) (resolutionRestrictedIso S φ)

theorem resolutionExt_left_element (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (q : ℤ) (s : E) (v : zVectorPiece k n q) :
    (actionMap (resolutionExtModule S φ)).f q
      (tmul (constantAlgebra (R := k) E).X (vectorComplex S) 0 q q (zero_add q)
        (scalarElement s) v)=resolutionScalar S φ q s v := by
  erw [transported_action_element]
  change (actionMap (fromOrdinaryObject (R := k) (resolutionOrdinaryComplex S φ))).f q
      (tmul (constantAlgebra (R := k) E).X
        (restrictedComplex (R := k) (resolutionOrdinaryComplex S φ))
        0 q q (zero_add q) (scalarElement s) v)=resolutionScalar S φ q s v
  exact MaoLuRightActions.ordinary_left_element (R := k) (resolutionOrdinaryComplex S φ) q s v

def resolutionExtOpModule (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    LeftModule (opposite (constantAlgebra (R := k) E)) :=
  (restrictScalars (MaoLuRightActions.constantOppositeIso (R := k) (S := E)).hom).obj
    (resolutionExtModule S φ)

theorem resolutionExt_right_element (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (q : ℤ) (s : E) (v : zVectorPiece k n q) :
    (leftAsRightAction (B := constantAlgebra (R := k) E) (resolutionExtOpModule S φ)).f q
      (tmul (vectorComplex S) (constantAlgebra (R := k) E).X q 0 q (add_zero q)
        v (scalarElement s))=resolutionScalar S φ q s v := by
  erw [leftAsRight_tmul (B := constantAlgebra (R := k) E)]
  simp only [mul_zero,Int.negOnePow_zero,one_smul]
  change leftElem (InternalModule.toBimodObj (opposite (constantAlgebra (R := k) E))
    ((restrictScalars (MaoLuRightActions.constantOppositeIso (R := k) (S := E)).hom).obj
      (resolutionExtModule S φ))) 0 q q (zero_add q) (scalarElement s) v=_
  rw [restrictElem]
  exact resolutionExt_left_element S φ q s v

theorem resolutionScalar_left_action (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i j q : ℤ) (h : i+j=q) (s : E) (a : zAlgPiece k i) (v : zVectorPiece k n j) :
    resolutionScalar S φ q s (homogeneousAction (vectorModule S) i j q h a v)=
      homogeneousAction (vectorModule S) i j q h a (resolutionScalar S φ j s v) := by
  apply Subtype.ext
  change (φ s).val (homogeneousAction (vectorModule S) i j q h a v).val=
    (homogeneousAction (vectorModule S) i j q h a (resolutionScalar S φ j s v)).val
  rw [vector_homogeneousAction_val,vector_homogeneousAction_val]
  exact (φ s).val.map_smul a.val v.val

end
end MaoLuKoszulBimodules
