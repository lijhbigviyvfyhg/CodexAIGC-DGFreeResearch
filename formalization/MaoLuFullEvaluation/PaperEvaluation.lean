import MaoLuFullEvaluation.BimoduleEvaluation

namespace MaoLuFullEvaluation
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulBimodules MaoLuKoszulDual
open MaoLuKoszulEvaluation MaoLuKoszulGenerators MaoLuFiniteCohomology
open MaoLuBimoduleBidual MaoLuBimod
noncomputable section
variable (k : Type) [Field k]

theorem originalFiniteFullEvaluation1_quasiIso (C : DGAlgebra.Algebra k)
    (N : Bimod (dgAlgebra (data1 k)) C)
    (hN : finiteCohomology (dgAlgebra (data1 k))
      ((toDerived (dgAlgebra (data1 k))).obj (InternalBimodule.toLeftModule N))) :
    bimoduleQuasiIsomorphisms (dgAlgebra (data1 k)) C
      (resolvedFullHomEvaluation (koszulBimodule1 k) N) :=
  resolvedFullHomEvaluation_quasiIso _ (koszulLeft_isKProjective1 k)
    (koszulRightActionUnit1_quasiIso k) N ((koszulCovariantSourceCells_iff1 k _).2 hN)

theorem originalFiniteFullEvaluation2_quasiIso (C : DGAlgebra.Algebra k)
    (N : Bimod (dgAlgebra (data2 k)) C)
    (hN : finiteCohomology (dgAlgebra (data2 k))
      ((toDerived (dgAlgebra (data2 k))).obj (InternalBimodule.toLeftModule N))) :
    bimoduleQuasiIsomorphisms (dgAlgebra (data2 k)) C
      (resolvedFullHomEvaluation (koszulBimodule2 k) N) :=
  resolvedFullHomEvaluation_quasiIso _ (koszulLeft_isKProjective2 k)
    (koszulRightActionUnit2_quasiIso k) N ((koszulCovariantSourceCells_iff2 k _).2 hN)

def originalFiniteFullEvaluationIso1 (C : DGAlgebra.Algebra k)
    (N : Bimod (dgAlgebra (data1 k)) C)
    (hN : finiteCohomology (dgAlgebra (data1 k))
      ((toDerived (dgAlgebra (data1 k))).obj (InternalBimodule.toLeftModule N))) :
    (toDerivedBimodule (dgAlgebra (data1 k)) C).obj
        ((koszulBimodule1 k).tensorBimod (leftProjectiveBimoduleModel (fullHomObject (koszulBimodule1 k) N))) ≅
      (toDerivedBimodule (dgAlgebra (data1 k)) C).obj N :=
  resolvedFullHomEvaluationDerivedIso _ (koszulLeft_isKProjective1 k)
    (koszulRightActionUnit1_quasiIso k) N ((koszulCovariantSourceCells_iff1 k _).2 hN)

def originalFiniteFullEvaluationIso2 (C : DGAlgebra.Algebra k)
    (N : Bimod (dgAlgebra (data2 k)) C)
    (hN : finiteCohomology (dgAlgebra (data2 k))
      ((toDerived (dgAlgebra (data2 k))).obj (InternalBimodule.toLeftModule N))) :
    (toDerivedBimodule (dgAlgebra (data2 k)) C).obj
        ((koszulBimodule2 k).tensorBimod (leftProjectiveBimoduleModel (fullHomObject (koszulBimodule2 k) N))) ≅
      (toDerivedBimodule (dgAlgebra (data2 k)) C).obj N :=
  resolvedFullHomEvaluationDerivedIso _ (koszulLeft_isKProjective2 k)
    (koszulRightActionUnit2_quasiIso k) N ((koszulCovariantSourceCells_iff2 k _).2 hN)

theorem originalDPicHomKernel_finite1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    finiteCohomology (dgAlgebra (data1 k)) ((toDerived (dgAlgebra (data1 k))).obj
      (InternalBimodule.toLeftModule (originalDPicHomKernel1 k x))) :=
  (finiteCohomology (dgAlgebra (data1 k))).prop_of_iso (originalDPicHomKernelShiftIso1 k x).symm
    ((finiteCohomology (dgAlgebra (data1 k))).le_shift
      (-MaoLuResidueOrbits.dpicResidueShiftIndex1 k x) _ (originalResidue_finiteCohomology (data1 k)))

theorem originalDPicHomKernel_finite2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    finiteCohomology (dgAlgebra (data2 k)) ((toDerived (dgAlgebra (data2 k))).obj
      (InternalBimodule.toLeftModule (originalDPicHomKernel2 k x))) :=
  (finiteCohomology (dgAlgebra (data2 k))).prop_of_iso (originalDPicHomKernelShiftIso2 k x).symm
    ((finiteCohomology (dgAlgebra (data2 k))).le_shift
      (-MaoLuResidueOrbits.dpicResidueShiftIndex2 k x) _ (originalResidue_finiteCohomology (data2 k)))

theorem originalDPicFullEvaluation1_quasiIso (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    bimoduleQuasiIsomorphisms (dgAlgebra (data1 k)) (constantAlgebra (R := k) (Truncated k 3))
      (resolvedFullHomEvaluation (koszulBimodule1 k) (originalDPicHomKernel1 k x)) :=
  resolvedFullHomEvaluation_quasiIso _ (koszulLeft_isKProjective1 k)
    (koszulRightActionUnit1_quasiIso k) _
    ((koszulCovariantSourceCells_iff1 k _).2 (originalDPicHomKernel_finite1 k x))

theorem originalDPicFullEvaluation2_quasiIso (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    bimoduleQuasiIsomorphisms (dgAlgebra (data2 k)) (constantAlgebra (R := k) (Truncated k 4))
      (resolvedFullHomEvaluation (koszulBimodule2 k) (originalDPicHomKernel2 k x)) :=
  resolvedFullHomEvaluation_quasiIso _ (koszulLeft_isKProjective2 k)
    (koszulRightActionUnit2_quasiIso k) _
    ((koszulCovariantSourceCells_iff2 k _).2 (originalDPicHomKernel_finite2 k x))

def originalDPicFullEvaluationIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    (toDerivedBimodule (dgAlgebra (data1 k)) (constantAlgebra (R := k) (Truncated k 3))).obj
        ((koszulBimodule1 k).tensorBimod (leftProjectiveBimoduleModel (originalDPicExtKernel1 k x))) ≅
      (toDerivedBimodule (dgAlgebra (data1 k)) (constantAlgebra (R := k) (Truncated k 3))).obj
        (originalDPicHomKernel1 k x) :=
  resolvedFullHomEvaluationDerivedIso _ (koszulLeft_isKProjective1 k)
    (koszulRightActionUnit1_quasiIso k) _
    ((koszulCovariantSourceCells_iff1 k _).2 (originalDPicHomKernel_finite1 k x))

def originalDPicFullEvaluationIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    (toDerivedBimodule (dgAlgebra (data2 k)) (constantAlgebra (R := k) (Truncated k 4))).obj
        ((koszulBimodule2 k).tensorBimod (leftProjectiveBimoduleModel (originalDPicExtKernel2 k x))) ≅
      (toDerivedBimodule (dgAlgebra (data2 k)) (constantAlgebra (R := k) (Truncated k 4))).obj
        (originalDPicHomKernel2 k x) :=
  resolvedFullHomEvaluationDerivedIso _ (koszulLeft_isKProjective2 k)
    (koszulRightActionUnit2_quasiIso k) _
    ((koszulCovariantSourceCells_iff2 k _).2 (originalDPicHomKernel_finite2 k x))

end
end MaoLuFullEvaluation
