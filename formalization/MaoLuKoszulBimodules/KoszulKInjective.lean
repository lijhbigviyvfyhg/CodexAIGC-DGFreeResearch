import MaoLuKoszulBimodules.OrdinaryKInjective
import MaoLuKoszulBimodules.PaperInjectiveComplexes
import MaoLuKoszulBimodules.ResolutionExtModule

namespace MaoLuKoszulBimodules
open Module CategoryTheory CategoryTheory.Limits HomologicalComplex DGAlgebra
open MaoLuKoszulDual MaoLuConstantModules MaoLuDG MaoLuResolution MaoLuExt
noncomputable section
variable {k : Type} [Field k]

theorem resolutionConstant1_isKInjective :
    IsKInjective (resolutionConstantModule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom) := by
  apply isKInjective_of_ordinary_nullHomotopy
  intro M hM f
  let e := ordinaryObjectIso (R := k) (paperExtComplex1 k)
  have h := (paperExtNullHomotopy1 hM (f≫e.hom)).compRight e.inv
  exact ⟨by simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id,zero_comp] using h⟩

theorem resolutionConstant2_isKInjective :
    IsKInjective (resolutionConstantModule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom) := by
  apply isKInjective_of_ordinary_nullHomotopy
  intro M hM f
  let e := ordinaryObjectIso (R := k) (paperExtComplex2 k)
  have h := (paperExtNullHomotopy2 hM (f≫e.hom)).compRight e.inv
  exact ⟨by simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id,zero_comp] using h⟩

theorem resolutionExt1_isKInjective :
    IsKInjective (resolutionExtModule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom) :=
  isKInjective_of_iso (resolutionExtIso (semiFree1 k) (zeroEndPresentation1 k).toAlgHom)
    resolutionConstant1_isKInjective

theorem resolutionExt2_isKInjective :
    IsKInjective (resolutionExtModule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom) :=
  isKInjective_of_iso (resolutionExtIso (semiFree2 k) (zeroEndPresentation2 k).toAlgHom)
    resolutionConstant2_isKInjective

end
end MaoLuKoszulBimodules
