import MaoLuTensorSupport
import MaoLuBimod.RightModuleEquivalence

namespace MaoLuDerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem koszulBraiding_comparison (K L : Complex.{u,u} R) :
    MaoLuBimod.braidMap K L=complexKoszulBraidingHom K L := by
  rfl

theorem oppositeAlgebra_comparison (A : DGAlgebra.Algebra R) :
    DGAlgebra.oppositeAlgebra A=MaoLuBimod.opposite A := by
  rfl

def inverseRightComparison (A : DGAlgebra.Algebra R) (M : LeftModule (MaoLuBimod.opposite A)) :
    (rightModuleOppositeEquivalence A).inverse.obj M ≅ MaoLuBimod.leftAsRight M :=
  ((rightModuleOppositeEquivalence A).unitIso.app (MaoLuBimod.leftAsRight M) ≪≫
    (rightModuleOppositeEquivalence A).inverse.mapIso (MaoLuBimod.leftRightIso M)).symm

end
end MaoLuDerivedTensor
