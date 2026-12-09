import MaoLuExact.SplitZero
import MaoLuExact.ZeroCycleKernel

namespace MaoLuExact
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
variable {R : Type} [CommRing R]

theorem paper_d_zero (D : MaoLuDG.DGData R) : (MaoLuExt.dgAlgebra D).X.d 0 1=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact zero_d_of_zero_scalar (paper_zero_scalar R D) x

theorem diagonalAugmentation1_quasiIsoAt_zero (R : Type) [CommRing R] :
    QuasiIsoAt (diagonalAugmentation1 R).hom 0 :=
  split_augmentation_quasiIsoAt_zero (diagonalAugmentation1 R).hom (diagonalSection3 (paperMaurerPair1 R))
    (diagonalSection3_augmentation (paperMaurerPair1 R))
    (finiteCell_nonnegative (MaoLuCY.pairCellData (diagonalCoefficients1 R))
      (enveloping_nonnegative (MaoLuExt.dgAlgebra (MaoLuDG.data1 R)) (paper_nonnegative R _)))
    (paper_nonnegative R _) (paper_d_zero _) (diagonalAugmentation1_zero_cycle_kernel R)

theorem diagonalAugmentation2_quasiIsoAt_zero (R : Type) [CommRing R] :
    QuasiIsoAt (diagonalAugmentation2 R).hom 0 :=
  split_augmentation_quasiIsoAt_zero (diagonalAugmentation2 R).hom (diagonalSection4 (paperMaurerTriple2 R))
    (diagonalSection4_augmentation (paperMaurerTriple2 R))
    (finiteCell_nonnegative (MaoLuCY.tripleCellData (diagonalCoefficients2 R))
      (enveloping_nonnegative (MaoLuExt.dgAlgebra (MaoLuDG.data2 R)) (paper_nonnegative R _)))
    (paper_nonnegative R _) (paper_d_zero _) (diagonalAugmentation2_zero_cycle_kernel R)

theorem diagonalAugmentation1_quasiIsoAt_nonpositive (R : Type) [CommRing R]
    (q : ℤ) (hq : q≤0) : QuasiIsoAt (diagonalAugmentation1 R).hom q := by
  by_cases h : q=0
  · subst q; exact diagonalAugmentation1_quasiIsoAt_zero R
  · exact diagonalAugmentation1_quasiIsoAt_negative R q (by omega)

theorem diagonalAugmentation2_quasiIsoAt_nonpositive (R : Type) [CommRing R]
    (q : ℤ) (hq : q≤0) : QuasiIsoAt (diagonalAugmentation2 R).hom q := by
  by_cases h : q=0
  · subst q; exact diagonalAugmentation2_quasiIsoAt_zero R
  · exact diagonalAugmentation2_quasiIsoAt_negative R q (by omega)

theorem diagonalAugmentation1_quasiIso_iff_positive_mono (R : Type) [CommRing R] :
    IsQuasiIso (diagonalAugmentation1 R) ↔
      ∀ q : ℤ, 0<q → Mono (homologyMap (diagonalAugmentation1 R).hom q) := by
  constructor
  · intro h q _
    exact (MaoLuCY.diagonalFiniteAugmentation3_quasiIso_iff_mono
      (MaoLuExt.dgAlgebra (MaoLuDG.data1 R)) (paperMaurerPair1 R)).1 h q
  · intro h
    apply (MaoLuCY.diagonalFiniteAugmentation3_quasiIso_iff_mono
      (MaoLuExt.dgAlgebra (MaoLuDG.data1 R)) (paperMaurerPair1 R)).2
    intro q
    change Mono (homologyMap (diagonalAugmentation1 R).hom q)
    by_cases hq : 0<q
    · exact h q hq
    · haveI := diagonalAugmentation1_quasiIsoAt_nonpositive R q (by omega)
      haveI : IsIso (homologyMap (diagonalAugmentation1 R).hom q) :=
        (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
      infer_instance

theorem diagonalAugmentation2_quasiIso_iff_positive_mono (R : Type) [CommRing R] :
    IsQuasiIso (diagonalAugmentation2 R) ↔
      ∀ q : ℤ, 0<q → Mono (homologyMap (diagonalAugmentation2 R).hom q) := by
  constructor
  · intro h q _
    exact (MaoLuCY.diagonalFiniteAugmentation4_quasiIso_iff_mono
      (MaoLuExt.dgAlgebra (MaoLuDG.data2 R)) (paperMaurerTriple2 R)).1 h q
  · intro h
    apply (MaoLuCY.diagonalFiniteAugmentation4_quasiIso_iff_mono
      (MaoLuExt.dgAlgebra (MaoLuDG.data2 R)) (paperMaurerTriple2 R)).2
    intro q
    change Mono (homologyMap (diagonalAugmentation2 R).hom q)
    by_cases hq : 0<q
    · exact h q hq
    · haveI := diagonalAugmentation2_quasiIsoAt_nonpositive R q (by omega)
      haveI : IsIso (homologyMap (diagonalAugmentation2 R).hom q) :=
        (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
      infer_instance

end
end MaoLuExact
