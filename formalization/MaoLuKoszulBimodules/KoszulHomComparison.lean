import MaoLuKoszulBimodules.ExtUnitDG
import MaoLuKoszulBimodules.KoszulKInjective
import MaoLuExt.EndDG
import DGAlgebra.ModuleHomQuasiIso

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuDG MaoLuResolution MaoLuExt MaoLuInvariants
noncomputable section
variable {k : Type} [Field k]

def koszulEndRestriction1 :
    (endDG (resolutionExtModule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom)).X⟶
      moduleHomComplex (residueDGModule (constant3 (k := k)))
        (resolutionExtModule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom) :=
  moduleHomPrecomp paperExtUnitDG1 _

def koszulEndRestriction2 :
    (endDG (resolutionExtModule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom)).X⟶
      moduleHomComplex (residueDGModule (constant4 (k := k)))
        (resolutionExtModule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom) :=
  moduleHomPrecomp paperExtUnitDG2 _

theorem koszulEndRestriction1_quasiIso : QuasiIso (koszulEndRestriction1 (k := k)) :=
  moduleHomPrecomp_quasiIso paperExtUnitDG1 paperExtUnitDG1_quasiIso _ resolutionExt1_isKInjective

theorem koszulEndRestriction2_quasiIso : QuasiIso (koszulEndRestriction2 (k := k)) :=
  moduleHomPrecomp_quasiIso paperExtUnitDG2 paperExtUnitDG2_quasiIso _ resolutionExt2_isKInjective

end
end MaoLuKoszulBimodules
