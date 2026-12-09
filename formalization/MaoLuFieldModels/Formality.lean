import MaoLuFieldModels.HomologySections
import MaoLuFieldModels.HomotopyDerived

namespace MaoLuFieldModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {k : Type} [Field k]
local instance formalityDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} k) :=
  HasDerivedCategory.standard _

def homologyModelHomotopyEquiv (K : CochainComplex (ModuleCat.{0} k) ℤ) :
    HomotopyEquiv (homologyComplex K) K := fieldQuasiIsoHomotopyEquiv (homologySectionMap K)

theorem homologyModel_hom_inv (K : CochainComplex (ModuleCat.{0} k) ℤ) :
    (homologyModelHomotopyEquiv K).hom≫(homologyModelHomotopyEquiv K).inv=𝟙 (homologyComplex K) :=
  zeroComplex_homotopic_eq _ _ (homologyModelHomotopyEquiv K).homotopyHomInvId

def homologyDerivedIso (K : CochainComplex (ModuleCat.{0} k) ℤ) :
    (DerivedCategory.Q (C := ModuleCat k)).obj (homologyComplex K)≅
      (DerivedCategory.Q (C := ModuleCat k)).obj K :=
  asIso ((DerivedCategory.Q (C := ModuleCat k)).map (homologySectionMap K))

end
end MaoLuFieldModels
