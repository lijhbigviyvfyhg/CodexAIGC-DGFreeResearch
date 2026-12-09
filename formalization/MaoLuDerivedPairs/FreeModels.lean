import MaoLuDerivedPairs.EndoComparison

namespace MaoLuDerivedPairs
open CategoryTheory DGAlgebra
noncomputable section
universe u
variable {k : Type u} [Field k]

def freeBimodule (A B : DGAlgebra.Algebra k) : Bimod A B :=
  MaoLuBimod.fromEnvelopingBimod (regularModule (MaoLuBimod.enveloping A B))

theorem freeBimodule_kFlat (A B : DGAlgebra.Algebra k) :
    MaoLuDerivedTensor.IsBimoduleKFlat (freeBimodule A B) :=
  MaoLuDerivedTensor.fromEnveloping_kFlat A B _ (isKProjective_regularModule _)

def freeTensorModelIso (A B C : DGAlgebra.Algebra k) :
    (derivedTensor A B C).obj
      ((MaoLuBimod.toDerivedBimodule A B).obj (freeBimodule A B),
        (MaoLuBimod.toDerivedBimodule B C).obj (freeBimodule B C)) ≅
    (MaoLuBimod.toDerivedBimodule A C).obj
      ((freeBimodule A B).tensorBimod (freeBimodule B C)) :=
  derivedTensorFlatModelIso A B C ⟨_,freeBimodule_kFlat A B⟩ ⟨_,freeBimodule_kFlat B C⟩

def freeTensorResolutionIso (A B C : DGAlgebra.Algebra k) :=
  derivedTensorResolutionIso A B C (freeBimodule A B) (freeBimodule B C)

end
end MaoLuDerivedPairs
