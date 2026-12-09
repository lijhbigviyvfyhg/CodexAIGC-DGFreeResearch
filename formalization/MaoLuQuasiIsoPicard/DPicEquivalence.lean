import MaoLuQuasiIsoPicard.GraphEquivalences

namespace MaoLuQuasiIsoPicard
open CategoryTheory HomologicalComplex DGAlgebra
open MaoLuBimod MaoLuDerivedTensor MaoLuDerivedPairs MaoLuCoherence
noncomputable section
universe u
variable {k : Type u} [Field k] {A B : DGAlgebra.Algebra k}

def modelInverseIso (M : MaoLuDerivedPairs.FlatBimodule (A,B))
    (N : MaoLuDerivedPairs.FlatBimodule (B,A))
    (e : (toDerivedBimodule A A).obj (M.obj.tensorBimod N.obj) ≅
      (toDerivedBimodule A A).obj (Bimod.regular A)) :
    ((explicitCurriedTensor A B A).obj ((MaoLuDerivedPairs.toFlatDerived (A,B)).obj M)).obj
      ((MaoLuDerivedPairs.toFlatDerived (B,A)).obj N) ≅
        (MaoLuDerivedPairs.toFlatDerived (A,A)).obj (flatUnit A) := by
  let F := (MaoLuDerivedPairs.flatBimoduleDerivedEquivalence (A,A)).functor
  exact F.preimageIso ((MaoLuDerivedPairs.flatBimoduleDerivedFactors (A,A)).app
    ((flatTensor A B A).obj (M,N)) ≪≫ e ≪≫
      ((MaoLuDerivedPairs.flatBimoduleDerivedFactors (A,A)).app (flatUnit A)).symm)

def resolvedGraphFlat (f : A ⟶ B) : MaoLuDerivedPairs.FlatBimodule (B,A) :=
  ⟨bimoduleResolutionSource (graph f),bimoduleResolution_kFlat (graph f)⟩

def resolvedReverseGraphFlat (f : A ⟶ B) : MaoLuDerivedPairs.FlatBimodule (A,B) :=
  ⟨bimoduleResolutionSource (reverseGraph f),bimoduleResolution_kFlat (reverseGraph f)⟩

def graphModel (f : A ⟶ B) : MaoLuDerivedPairs.FlatDerivedBimodule (B,A) :=
  (MaoLuDerivedPairs.toFlatDerived (B,A)).obj (resolvedGraphFlat f)

def reverseGraphModel (f : A ⟶ B) : MaoLuDerivedPairs.FlatDerivedBimodule (A,B) :=
  (MaoLuDerivedPairs.toFlatDerived (A,B)).obj (resolvedReverseGraphFlat f)

def graphModel_leftInverse (f : A ⟶ B) (hf : QuasiIso f.hom) :
    ((explicitCurriedTensor A B A).obj (reverseGraphModel f)).obj (graphModel f) ≅
      (MaoLuDerivedPairs.toFlatDerived (A,A)).obj (flatUnit A) :=
  modelInverseIso (resolvedReverseGraphFlat f) (resolvedGraphFlat f) (reverseResolvedTensorIso f hf)

def graphModel_rightInverse (f : A ⟶ B) (hf : QuasiIso f.hom) :
    ((explicitCurriedTensor B A B).obj (graphModel f)).obj (reverseGraphModel f) ≅
      (MaoLuDerivedPairs.toFlatDerived (B,B)).obj (flatUnit B) :=
  modelInverseIso (resolvedGraphFlat f) (resolvedReverseGraphFlat f) (forwardResolvedTensorIso f hf)

def quasiIsoDPicEquiv (f : A ⟶ B) (hf : QuasiIso f.hom) :
    DPic A ≃* DPic B :=
  MaoLuPicardTransport.DPicEquivOfInverseBimodules (A := A) (B := B)
    (reverseGraphModel f) (graphModel f) (graphModel_leftInverse f hf) (graphModel_rightInverse f hf)

end
end MaoLuQuasiIsoPicard
