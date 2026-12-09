import MaoLuDerivedPairs.FlatTensor

namespace MaoLuDerivedPairs
open CategoryTheory DGAlgebra
open MaoLuDerivedTensor
noncomputable section
universe u
variable {k : Type u} [Field k] (A B C : DGAlgebra.Algebra k)

def derivedTensor : MaoLuBimod.DerivedBimodule A B × MaoLuBimod.DerivedBimodule B C ⥤
    MaoLuBimod.DerivedBimodule A C :=
  ((flatBimoduleDerivedEquivalence (A,B)).inverse.prod (flatBimoduleDerivedEquivalence (B,C)).inverse) ⋙
    derivedFlatTensor A B C ⋙ (flatBimoduleDerivedEquivalence (A,C)).functor

def derivedTensorFlatModelIso (M : FlatBimodule (A,B)) (N : FlatBimodule (B,C)) :
    (derivedTensor A B C).obj
      ((MaoLuBimod.toDerivedBimodule A B).obj M.obj,(MaoLuBimod.toDerivedBimodule B C).obj N.obj) ≅
    (MaoLuBimod.toDerivedBimodule A C).obj (M.obj.tensorBimod N.obj) := by
  let E₁ := flatBimoduleDerivedEquivalence (A,B)
  let E₂ := flatBimoduleDerivedEquivalence (B,C)
  let E₃ := flatBimoduleDerivedEquivalence (A,C)
  let φ₁ := (flatBimoduleDerivedFactors (A,B)).app M
  let φ₂ := (flatBimoduleDerivedFactors (B,C)).app N
  refine (derivedTensor A B C).mapIso (φ₁.symm.prod φ₂.symm) ≪≫ ?_
  let e₁ := (E₁.unitIso.app ((toFlatDerived (A,B)).obj M)).symm
  let e₂ := (E₂.unitIso.app ((toFlatDerived (B,C)).obj N)).symm
  exact E₃.functor.mapIso
      ((derivedFlatTensor A B C).mapIso (e₁.prod e₂) ≪≫
        (derivedFlatTensorFactors A B C).app (M,N)) ≪≫
    (flatBimoduleDerivedFactors (A,C)).app ((flatTensor A B C).obj (M,N))

def derivedTensorResolutionIso (M : Bimod A B) (N : Bimod B C) :
    (derivedTensor A B C).obj
      ((MaoLuBimod.toDerivedBimodule A B).obj M,(MaoLuBimod.toDerivedBimodule B C).obj N) ≅
    (MaoLuBimod.toDerivedBimodule A C).obj
      ((MaoLuBimod.bimoduleResolutionSource M).tensorBimod (MaoLuBimod.bimoduleResolutionSource N)) :=
  (derivedTensor A B C).mapIso
      ((MaoLuBimod.bimoduleResolutionDerivedIso M).symm.prod
        (MaoLuBimod.bimoduleResolutionDerivedIso N).symm) ≪≫
    derivedTensorFlatModelIso A B C ⟨_,bimoduleResolution_kFlat M⟩ ⟨_,bimoduleResolution_kFlat N⟩

end
end MaoLuDerivedPairs
