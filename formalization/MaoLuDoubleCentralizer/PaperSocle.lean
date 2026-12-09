import MaoLuDoubleCentralizer.ResidueCochainScalars

namespace MaoLuDoubleCentralizer
open Module CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulDual MaoLuConstantModules MaoLuKoszulBimodules MaoLuInvariants
noncomputable section
variable {k : Type} [Field k]

theorem presentation1_root_shift :
    ((zeroEndPresentation1 k) (root k 3)).val=shift k 3 := by
  change (polynomialEndMap (semiFree1 k) (shift1 k) shift1_cube
    (AdjoinRoot.root ((Polynomial.X : Polynomial k)^3))).val=shift k 3
  rw [polynomialEndMap_root]
  rfl

theorem presentation2_root_shift :
    ((zeroEndPresentation2 k) (root k 4)).val=shift k 4 := by
  change (polynomialEndMap (semiFree2 k) (shift2 k) shift2_fourth
    (AdjoinRoot.root ((Polynomial.X : Polynomial k)^4))).val=shift k 4
  rw [polynomialEndMap_root]
  rfl

theorem paperSocle1_eval_cell (r : ℤ)
    (f : aLinearCochains (residueDGModule (constant3 (k := k)))
      (resolutionExtModule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom) r) :
    cochainEvaluateResidueOne (vectorComplex (semiFree1 k)) r f.val=
      gradedCell r 0 (coefficient r 0
        (cochainEvaluateResidueOne (vectorComplex (semiFree1 k)) r f.val)) := by
  apply graded_shift_kernel_cell (by decide : 0<3)
  exact residueCochain_shift_zero (semiFree1 k) (zeroEndPresentation1 k).toAlgHom
    constant3 (root k 3) (by simp [constant3,coord_root]) presentation1_root_shift r f

theorem paperSocle2_eval_cell (r : ℤ)
    (f : aLinearCochains (residueDGModule (constant4 (k := k)))
      (resolutionExtModule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom) r) :
    cochainEvaluateResidueOne (vectorComplex (semiFree2 k)) r f.val=
      gradedCell r 0 (coefficient r 0
        (cochainEvaluateResidueOne (vectorComplex (semiFree2 k)) r f.val)) := by
  apply graded_shift_kernel_cell (by decide : 0<4)
  exact residueCochain_shift_zero (semiFree2 k) (zeroEndPresentation2 k).toAlgHom
    constant4 (root k 4) (by simp [constant4,coord_root]) presentation2_root_shift r f

end
end MaoLuDoubleCentralizer
