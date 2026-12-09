import MaoLuRightActions.EndRingTransport
import MaoLuCentralBimod.RegularScalar

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuCentralBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def strictScalarRingHom (M : LeftModule (constantAlgebra (R := R) S)) : S→+*End M where
  toFun := MaoLuCentralBimod.scalarEnd M
  map_one' := by
    apply Mod_.hom_ext
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact scalarLinear_one M q m
  map_mul' s t := by
    apply Mod_.hom_ext
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact scalarLinear_mul M q s t m
  map_zero' := by
    apply Mod_.hom_ext
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    letI := componentModule M q
    exact zero_smul S m
  map_add' s t := by
    apply Mod_.hom_ext
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    letI := componentModule M q
    exact add_smul s t m

def derivedScalarRingHom (M : LeftModule (constantAlgebra (R := R) S)) :
    S→+*End ((toDerived (constantAlgebra S)).obj M) :=
  (functorEndRingHom (toDerived (constantAlgebra S)) M).comp (strictScalarRingHom M)

end
end MaoLuRightActions
