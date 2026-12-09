import MaoLuCentralBimod

namespace MaoLuShiftTwists
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open MaoLuBimod MaoLuDerivedTensor MaoLuQuasiIsoPicard
noncomputable section
variable {k : Type} [Field k] (A : DGAlgebra.Algebra k)

def derivedTensorOfLeftFlatIso (M N : Bimod A A)
    (hN : IsKFlat ((forgetRightAction A A).obj N)) :
    (toDerivedBimodule A A).obj M ⊗ (toDerivedBimodule A A).obj N ≅
      (toDerivedBimodule A A).obj (M.tensorBimod N) := by
  let Q := toDerivedBimodule A A
  let q := tensorMap (A := A) (B := A) (C := A) (bimoduleResolutionMap M) (bimoduleResolutionMap N)
  have hq : QuasiIso q.hom := tensorMap_quasiIso_of_leftKFlat _ _
    (bimoduleResolution_quasiIso M) (bimoduleResolution_quasiIso N)
    (bimoduleResolution_kFlat N).1 hN
  letI : IsIso (Q.map q) := (toDerivedBimodule_map_isIso_iff A A q).2 hq
  exact derivedTensorResolutionIso A M N ≪≫ asIso (Q.map q)

end
end MaoLuShiftTwists
