import MaoLuDoubleCentralizer.SocleComparison
import MaoLuDoubleCentralizer.PaperSocle

namespace MaoLuDoubleCentralizer
open Module CategoryTheory HomologicalComplex DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulDual MaoLuConstantModules MaoLuKoszulBimodules MaoLuInvariants
noncomputable section

def originalDoubleCentralizer1 (k : Type) [CommRing k] [Nontrivial k] :
    dgAlgebra (data1 k)⟶endDG (resolutionExtModule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom) :=
  doubleCentralizerMap (semiFree1 k) (zeroEndPresentation1 k).toAlgHom

def originalDoubleCentralizer2 (k : Type) [CommRing k] [Nontrivial k] :
    dgAlgebra (data2 k)⟶endDG (resolutionExtModule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom) :=
  doubleCentralizerMap (semiFree2 k) (zeroEndPresentation2 k).toAlgHom

theorem paperSocleComparison1_isIso (k : Type) [Field k] :
    IsIso ((originalDoubleCentralizer1 k).hom≫koszulEndRestriction1 (k := k)) :=
  leftOperatorRestriction_isIso (semiFree1 k) (zeroEndPresentation1 k).toAlgHom 0 rfl constant3
    (polynomialEndMap_scalarVector (semiFree1 k) (shift1 k) shift1_cube rfl (by decide))
    paperSocle1_eval_cell

theorem paperSocleComparison2_isIso (k : Type) [Field k] :
    IsIso ((originalDoubleCentralizer2 k).hom≫koszulEndRestriction2 (k := k)) :=
  leftOperatorRestriction_isIso (semiFree2 k) (zeroEndPresentation2 k).toAlgHom 0 rfl constant4
    (polynomialEndMap_scalarVector (semiFree2 k) (shift2 k) shift2_fourth rfl (by decide))
    paperSocle2_eval_cell

def paperSocleComparisonIso1 (k : Type) [Field k] :
    (dgAlgebra (data1 k)).X≅
      moduleHomComplex (residueDGModule (constant3 (k := k)))
        (resolutionExtModule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom) := by
  letI := paperSocleComparison1_isIso k
  exact asIso ((originalDoubleCentralizer1 k).hom≫koszulEndRestriction1)

def paperSocleComparisonIso2 (k : Type) [Field k] :
    (dgAlgebra (data2 k)).X≅
      moduleHomComplex (residueDGModule (constant4 (k := k)))
        (resolutionExtModule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom) := by
  letI := paperSocleComparison2_isIso k
  exact asIso ((originalDoubleCentralizer2 k).hom≫koszulEndRestriction2)

theorem originalDoubleCentralizer1_quasiIso (k : Type) [Field k] :
    QuasiIso (originalDoubleCentralizer1 k).hom := by
  letI := koszulEndRestriction1_quasiIso (k := k)
  letI := paperSocleComparison1_isIso k
  exact (quasiIso_iff_comp_right (originalDoubleCentralizer1 k).hom
    (koszulEndRestriction1 (k := k))).1 inferInstance

theorem originalDoubleCentralizer2_quasiIso (k : Type) [Field k] :
    QuasiIso (originalDoubleCentralizer2 k).hom := by
  letI := koszulEndRestriction2_quasiIso (k := k)
  letI := paperSocleComparison2_isIso k
  exact (quasiIso_iff_comp_right (originalDoubleCentralizer2 k).hom
    (koszulEndRestriction2 (k := k))).1 inferInstance

end
end MaoLuDoubleCentralizer
