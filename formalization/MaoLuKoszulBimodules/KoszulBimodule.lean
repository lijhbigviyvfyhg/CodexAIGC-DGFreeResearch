import MaoLuKoszulBimodules.ResolutionExtModule
import MaoLuKoszulBimodules.ConstantRightMiddle

set_option maxRecDepth 3000
set_option maxHeartbeats 200000

namespace MaoLuKoszulBimodules
open Module CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuBimod MaoLuKoszulDual MaoLuConstantModules
open scoped Mon_Class
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

theorem resolution_bimodule_middle (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    actionMap (vectorModule S) ▷ (constantAlgebra (R := k) E).X ≫
        leftAsRightAction (B := constantAlgebra E) (resolutionExtOpModule S φ)=
      (α_ (dgAlgebra D).X (vectorComplex S) (constantAlgebra E).X).hom ≫
        (dgAlgebra D).X ◁ leftAsRightAction (B := constantAlgebra E) (resolutionExtOpModule S φ) ≫
          actionMap (vectorModule S) := by
  refine constant_right_middle_of_elements (dgAlgebra D) (vectorComplex S)
    (actionMap (vectorModule S))
    (leftAsRightAction (B := constantAlgebra E) (resolutionExtOpModule S φ)) ?_
  intro i j q h a v b
  exact (resolutionExt_right_element S φ q b.val
    (homogeneousAction (vectorModule S) i j q h a v)).trans
    ((resolutionScalar_left_action S φ i j q h b.val a v).trans
      (congrArg (homogeneousAction (vectorModule S) i j q h a)
        (resolutionExt_right_element S φ j b.val v)).symm)

/-- The original finite k-resolution with genuine left A and right Ext actions. -/
def resolutionBimodule (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    Bimod (dgAlgebra D) (constantAlgebra (R := k) E) where
  X := vectorComplex S
  actLeft := actionMap (vectorModule S)
  one_actLeft := Mod_Class.one_smul (M := (dgAlgebra D).X) (vectorModule S).X
  left_assoc := Mod_Class.mul_smul (M := (dgAlgebra D).X) (vectorModule S).X
  actRight := leftAsRightAction (B := constantAlgebra E) (resolutionExtOpModule S φ)
  actRight_one := leftAsRight_unit (resolutionExtOpModule S φ)
  right_assoc := leftAsRight_assoc (resolutionExtOpModule S φ)
  middle_assoc := resolution_bimodule_middle S φ

theorem resolutionBimodule_right (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (q : ℤ) (s : E) (v : zVectorPiece k n q) :
    rightElem (resolutionBimodule S φ) q 0 q (add_zero q) v (scalarElement s)=
      resolutionScalar S φ q s v := resolutionExt_right_element S φ q s v

def resolutionBimodule_leftIso (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    (forgetRightAction _ _).obj (resolutionBimodule S φ)≅vectorModule S := Iso.refl _

def koszulBimodule1 (k : Type) [CommRing k] [Nontrivial k] :
    Bimod (dgAlgebra (data1 k)) (constantAlgebra (R := k) (Truncated k 3)) :=
  resolutionBimodule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom

def koszulBimodule2 (k : Type) [CommRing k] [Nontrivial k] :
    Bimod (dgAlgebra (data2 k)) (constantAlgebra (R := k) (Truncated k 4)) :=
  resolutionBimodule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom

end
end MaoLuKoszulBimodules
