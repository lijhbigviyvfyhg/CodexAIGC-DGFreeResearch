import MaoLuQuasiIsoPicard.DerivedRestriction

namespace MaoLuQuasiIsoPicard
open CategoryTheory HomologicalComplex DGAlgebra
open MaoLuScalar MaoLuBimod MaoLuDerivedTensor
noncomputable section
universe u
variable {k : Type u} [Field k] {A B : DGAlgebra.Algebra k}

theorem graph_left_kFlat (f : A ⟶ B) :
    IsKFlat ((forgetRightAction B A).obj (graph f)) := isKFlat_regularModule B

def forwardGraphCounitIso (f : A ⟶ B) (hf : QuasiIso f.hom) :
    (toDerivedBimodule B B).obj ((graph f).tensorBimod (bimoduleResolutionSource (reverseGraph f))) ≅
      (toDerivedBimodule B B).obj (Bimod.regular B) := by
  let P := bimoduleResolutionSource (reverseGraph f)
  let Q := toDerivedBimodule A B
  let F := derivedLeftRestriction f B
  letI := derivedLeftRestriction_isEquivalence f hf B
  let η := scalarUnitBimodGeneric f P
  letI : IsIso (Q.map η) :=
    (toDerivedBimodule_map_isIso_iff A B η).2
      (scalarUnitBimod_quasiIso f hf P (bimoduleResolution_kFlat (reverseGraph f)).1)
  exact F.preimageIso ((derivedLeftRestrictionFactors f B).app ((graph f).tensorBimod P) ≪≫
    (asIso (Q.map η)).symm ≪≫ bimoduleResolutionDerivedIso (reverseGraph f) ≪≫
    ((derivedLeftRestrictionFactors f B).app (Bimod.regular B)).symm)

def forwardResolvedTensorIso (f : A ⟶ B) (hf : QuasiIso f.hom) :
    (toDerivedBimodule B B).obj
      ((bimoduleResolutionSource (graph f)).tensorBimod (bimoduleResolutionSource (reverseGraph f))) ≅
      (toDerivedBimodule B B).obj (Bimod.regular B) := by
  let P := bimoduleResolutionSource (reverseGraph f)
  let q := tensorMap (bimoduleResolutionMap (graph f)) (𝟙 P)
  have hq : QuasiIso q.hom := tensorMap_quasiIso_of_leftKFlat _ _
    (bimoduleResolution_quasiIso (graph f)) (inferInstanceAs (QuasiIso (𝟙 P.X)))
    (bimoduleResolution_kFlat (reverseGraph f)).1 (bimoduleResolution_kFlat (reverseGraph f)).1
  letI : IsIso ((toDerivedBimodule B B).map q) :=
    (toDerivedBimodule_map_isIso_iff B B q).2 hq
  exact asIso ((toDerivedBimodule B B).map q) ≪≫ forwardGraphCounitIso f hf

def reverseResolvedTensorIso (f : A ⟶ B) (hf : QuasiIso f.hom) :
    (toDerivedBimodule A A).obj
      ((bimoduleResolutionSource (reverseGraph f)).tensorBimod (bimoduleResolutionSource (graph f))) ≅
      (toDerivedBimodule A A).obj (Bimod.regular A) := by
  let q := tensorMap (bimoduleResolutionMap (reverseGraph f)) (bimoduleResolutionMap (graph f))
  have hq : QuasiIso q.hom := tensorMap_quasiIso_of_leftKFlat _ _
    (bimoduleResolution_quasiIso (reverseGraph f)) (bimoduleResolution_quasiIso (graph f))
    (bimoduleResolution_kFlat (graph f)).1 (graph_left_kFlat f)
  letI : IsIso ((toDerivedBimodule A A).map q) :=
    (toDerivedBimodule_map_isIso_iff A A q).2 hq
  exact asIso ((toDerivedBimodule A A).map q) ≪≫ graphReverseTensorDerivedIso f hf

end
end MaoLuQuasiIsoPicard
