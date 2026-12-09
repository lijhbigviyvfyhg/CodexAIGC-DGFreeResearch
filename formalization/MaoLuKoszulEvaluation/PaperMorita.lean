import MaoLuKoszulEvaluation.CompactMorita
import MaoLuKoszulEvaluation.PaperHomKernels

set_option maxHeartbeats 1000000

namespace MaoLuKoszulEvaluation
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulBimodules MaoLuKoszulDual
open MaoLuKoszulGenerators MaoLuKoszulRestricted MaoLuFiniteCohomology
open MaoLuKoszulPerfect
noncomputable section
variable (k : Type) [Field k]

theorem koszulCovariantSourceCells_iff1 (X : Derived (dgAlgebra (data1 k))) :
    retractCells ((toDerived (dgAlgebra (data1 k))).obj
      (InternalBimodule.toLeftModule (koszulBimodule1 k))) X ↔
      finiteCohomology (dgAlgebra (data1 k)) X := by
  constructor
  · intro h
    exact (original_finiteCohomology_iff_retractCells X).2
      (retractCells_change_generator (koszulLeftResolutionDerivedIso1 k) h)
  · intro h
    exact retractCells_change_generator (koszulLeftResolutionDerivedIso1 k).symm
      ((original_finiteCohomology_iff_retractCells X).1 h)

theorem koszulCovariantSourceCells_iff2 (X : Derived (dgAlgebra (data2 k))) :
    retractCells ((toDerived (dgAlgebra (data2 k))).obj
      (InternalBimodule.toLeftModule (koszulBimodule2 k))) X ↔
      finiteCohomology (dgAlgebra (data2 k)) X := by
  constructor
  · intro h
    exact (original_finiteCohomology_iff_retractCells X).2
      (retractCells_change_generator (koszulLeftResolutionDerivedIso2 k) h)
  · intro h
    exact retractCells_change_generator (koszulLeftResolutionDerivedIso2 k).symm
      ((original_finiteCohomology_iff_retractCells X).1 h)

theorem koszulTensorHomUnit_compact1 (X : Derived (constantAlgebra (R := k) (Truncated k 3)))
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    IsIso ((moduleTensorHomAdjunction (koszulBimodule1 k)).unit.app X) :=
  moduleUnit_compact_isIso _ (koszulLeft_isKProjective1 k) (koszulRightActionUnit1_quasiIso k) X hX

theorem koszulTensorHomUnit_compact2 (X : Derived (constantAlgebra (R := k) (Truncated k 4)))
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    IsIso ((moduleTensorHomAdjunction (koszulBimodule2 k)).unit.app X) :=
  moduleUnit_compact_isIso _ (koszulLeft_isKProjective2 k) (koszulRightActionUnit2_quasiIso k) X hX

theorem koszulTensorHomCounit_finite1 (X : Derived (dgAlgebra (data1 k)))
    (hX : finiteCohomology (dgAlgebra (data1 k)) X) :
    IsIso ((moduleTensorHomAdjunction (koszulBimodule1 k)).counit.app X) :=
  moduleCounit_retractCells_isIso _ (koszulLeft_isKProjective1 k)
    (koszulRightActionUnit1_quasiIso k) X ((koszulCovariantSourceCells_iff1 k X).2 hX)

theorem koszulTensorHomCounit_finite2 (X : Derived (dgAlgebra (data2 k)))
    (hX : finiteCohomology (dgAlgebra (data2 k)) X) :
    IsIso ((moduleTensorHomAdjunction (koszulBimodule2 k)).counit.app X) :=
  moduleCounit_retractCells_isIso _ (koszulLeft_isKProjective2 k)
    (koszulRightActionUnit2_quasiIso k) X ((koszulCovariantSourceCells_iff2 k X).2 hX)

/-- Actual covariant tensor/Hom Morita equivalence on precisely Perf(E1) and
D_fd(A1), using the canonical restricted unit and counit. -/
def koszulCovariantMoritaEquivalence1 :
    (perfectObjects (constantAlgebra (R := k) (Truncated k 3))).FullSubcategory ≌
      (finiteCohomology (dgAlgebra (data1 k))).FullSubcategory :=
  (compactMoritaEquivalence (koszulBimodule1 k)
    (koszulLeft_isKProjective1 k) (koszulRightActionUnit1_quasiIso k)).trans
    (propertyIffEquivalence _ _ (koszulCovariantSourceCells_iff1 k))

def koszulCovariantMoritaEquivalence2 :
    (perfectObjects (constantAlgebra (R := k) (Truncated k 4))).FullSubcategory ≌
      (finiteCohomology (dgAlgebra (data2 k))).FullSubcategory :=
  (compactMoritaEquivalence (koszulBimodule2 k)
    (koszulLeft_isKProjective2 k) (koszulRightActionUnit2_quasiIso k)).trans
    (propertyIffEquivalence _ _ (koszulCovariantSourceCells_iff2 k))

def koszulCovariantMoritaForwardComparison1 :
    (koszulCovariantMoritaEquivalence1 k).functor ⋙ (finiteCohomology (dgAlgebra (data1 k))).ι ≅
      (perfectObjects (constantAlgebra (R := k) (Truncated k 3))).ι ⋙
        MaoLuTensorAction.moduleTensorFunctor (koszulBimodule1 k) := Iso.refl _

def koszulCovariantMoritaForwardComparison2 :
    (koszulCovariantMoritaEquivalence2 k).functor ⋙ (finiteCohomology (dgAlgebra (data2 k))).ι ≅
      (perfectObjects (constantAlgebra (R := k) (Truncated k 4))).ι ⋙
        MaoLuTensorAction.moduleTensorFunctor (koszulBimodule2 k) := Iso.refl _

def koszulCovariantMoritaInverseComparison1 :
    (koszulCovariantMoritaEquivalence1 k).inverse ⋙
        (perfectObjects (constantAlgebra (R := k) (Truncated k 3))).ι ≅
      (finiteCohomology (dgAlgebra (data1 k))).ι ⋙ moduleHomFunctor (koszulBimodule1 k) := Iso.refl _

def koszulCovariantMoritaInverseComparison2 :
    (koszulCovariantMoritaEquivalence2 k).inverse ⋙
        (perfectObjects (constantAlgebra (R := k) (Truncated k 4))).ι ≅
      (finiteCohomology (dgAlgebra (data2 k))).ι ⋙ moduleHomFunctor (koszulBimodule2 k) := Iso.refl _

def koszulCovariantHomResidueIso1 :
    (moduleHomFunctor (koszulBimodule1 k)).obj
        ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) ≅
      (toDerived (constantAlgebra (R := k) (Truncated k 3))).obj
        (regularModule (constantAlgebra (R := k) (Truncated k 3))) :=
  (moduleHomFunctor (koszulBimodule1 k)).mapIso (koszulLeftResolutionDerivedIso1 k).symm ≪≫
    moduleHomSourceImageIso _ (koszulLeft_isKProjective1 k) (koszulRightActionUnit1_quasiIso k)

def koszulCovariantHomResidueIso2 :
    (moduleHomFunctor (koszulBimodule2 k)).obj
        ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) ≅
      (toDerived (constantAlgebra (R := k) (Truncated k 4))).obj
        (regularModule (constantAlgebra (R := k) (Truncated k 4))) :=
  (moduleHomFunctor (koszulBimodule2 k)).mapIso (koszulLeftResolutionDerivedIso2 k).symm ≪≫
    moduleHomSourceImageIso _ (koszulLeft_isKProjective2 k) (koszulRightActionUnit2_quasiIso k)

/-- Only the underlying left Ext module is identified here. The full candidate
kernel was already constructed, and its right action is not replaced by this iso. -/
def originalDPicExtKernelShiftIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    (toDerived (constantAlgebra (R := k) (Truncated k 3))).obj
        (InternalBimodule.toLeftModule (originalDPicExtKernel1 k x)) ≅
      ((toDerived (constantAlgebra (R := k) (Truncated k 3))).obj
        (regularModule (constantAlgebra (R := k) (Truncated k 3))))⟦-MaoLuResidueOrbits.dpicResidueShiftIndex1 k x⟧ :=
  ((moduleHomProjectiveFactors (koszulBimodule1 k) (koszulLeft_isKProjective1 k)).app
    (InternalBimodule.toLeftModule (originalDPicHomKernel1 k x))).symm ≪≫
    (moduleHomFunctor (koszulBimodule1 k)).mapIso (originalDPicHomKernelShiftIso1 k x) ≪≫
    ((moduleHomFunctor (koszulBimodule1 k)).commShiftIso
      (-MaoLuResidueOrbits.dpicResidueShiftIndex1 k x)).app
        ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) ≪≫
    (shiftFunctor (Derived (constantAlgebra (R := k) (Truncated k 3)))
      (-MaoLuResidueOrbits.dpicResidueShiftIndex1 k x)).mapIso (koszulCovariantHomResidueIso1 k)

def originalDPicExtKernelShiftIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    (toDerived (constantAlgebra (R := k) (Truncated k 4))).obj
        (InternalBimodule.toLeftModule (originalDPicExtKernel2 k x)) ≅
      ((toDerived (constantAlgebra (R := k) (Truncated k 4))).obj
        (regularModule (constantAlgebra (R := k) (Truncated k 4))))⟦-MaoLuResidueOrbits.dpicResidueShiftIndex2 k x⟧ :=
  ((moduleHomProjectiveFactors (koszulBimodule2 k) (koszulLeft_isKProjective2 k)).app
    (InternalBimodule.toLeftModule (originalDPicHomKernel2 k x))).symm ≪≫
    (moduleHomFunctor (koszulBimodule2 k)).mapIso (originalDPicHomKernelShiftIso2 k x) ≪≫
    ((moduleHomFunctor (koszulBimodule2 k)).commShiftIso
      (-MaoLuResidueOrbits.dpicResidueShiftIndex2 k x)).app
        ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) ≪≫
    (shiftFunctor (Derived (constantAlgebra (R := k) (Truncated k 4)))
      (-MaoLuResidueOrbits.dpicResidueShiftIndex2 k x)).mapIso (koszulCovariantHomResidueIso2 k)

end
end MaoLuKoszulEvaluation
