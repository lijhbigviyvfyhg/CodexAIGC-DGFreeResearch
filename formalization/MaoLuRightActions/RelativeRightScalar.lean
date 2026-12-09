import MaoLuRightActions.RightScalarBimodule
import MaoLuCentralBimod.RegularScalar

namespace MaoLuRightActions
open CategoryTheory MonoidalCategory HomologicalComplex Limits DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod MaoLuTwistFaithful MaoLuCentralBimod MaoLuDerivedTensor
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem relativeTensorRightScalar_regular
    (M : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S) :
    relativeTensorMap (𝟙 (forgetLeftActionObj M))
      (MaoLuCentralBimod.scalarEnd (regularModule (constantAlgebra S)) s)≫
        (relativeTensorRegularIso (forgetLeftActionObj M)).hom=
      (relativeTensorRegularIso (forgetLeftActionObj M)).hom≫(rightScalarLeftMap M s).hom := by
  let A := constantAlgebra (R := R) S
  let P := forgetLeftActionObj M
  let N := regularModule A
  let f := rightScalarRightMap M s
  have hb : relativeTensorMap (𝟙 P) (MaoLuCentralBimod.scalarEnd N s)=relativeTensorMap f (𝟙 N) := by
    apply relativeTensor_hom_ext P N
    rw [relativeTensorπ_map,relativeTensorπ_map]
    change (𝟙 P.X⊗ₘ(MaoLuCentralBimod.scalarEnd N s).hom)≫relativeTensorπ P N=
      (f.hom⊗ₘ𝟙 N.X)≫relativeTensorπ P N
    rw [MonoidalCategory.id_tensorHom,MonoidalCategory.tensorHom_id,rightScalarRightMap_hom,
      scalarEnd_leftElement]
    exact (balanced_element P (InternalModule.toBimodObj A N) (constantElement s)).symm
  rw [hb]
  change relativeTensorMap f (𝟙 N)≫(relativeTensorRegularIso P).hom=
    (relativeTensorRegularIso P).hom≫f.hom
  exact MaoLuTensorShift.relativeTensorRegularIso_naturality f

end
end MaoLuRightActions
