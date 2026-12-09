import MaoLuDPicTwists.GraphComposition

namespace MaoLuDPicTwists
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open MaoLuBimod MaoLuDerivedTensor MaoLuQuasiIsoPicard MaoLuPicardTransport
noncomputable section
universe u
variable {k : Type u} [Field k] {A : DGAlgebra.Algebra k}

def graphUnit (f : A ⟶ A) (hf : QuasiIso f.hom) : ModelDPic A where
  val := toSkeleton (C := ModelEnd A) (graphModel f)
  inv := toSkeleton (C := ModelEnd A) (reverseGraphModel f)
  val_inv := by
    rw [←Skeleton.toSkeleton_tensorObj,Skeleton.one_eq]
    exact congr_toSkeleton_of_iso (graphModel_rightInverse f hf)
  inv_val := by
    rw [←Skeleton.toSkeleton_tensorObj,Skeleton.one_eq]
    exact congr_toSkeleton_of_iso (graphModel_leftInverse f hf)

def graphClass (f : A ⟶ A) (hf : QuasiIso f.hom) : DPic A :=
  modelPicardToActual A (graphUnit f hf)

theorem graphClass_val (f : A ⟶ A) (hf : QuasiIso f.hom) :
    (graphClass f hf).val=toSkeleton ((toDerivedBimodule A A).obj (graph f)) := by
  rw [graphClass,modelPicardToActual_class]
  exact congr_toSkeleton_of_iso
    ((MaoLuDerivedPairs.flatBimoduleDerivedEquivalence (A,A)).functor.mapIso
      (preCounitIso (C := ModelEnd A) (graphModel f)) ≪≫
      (MaoLuDerivedPairs.flatBimoduleDerivedFactors (A,A)).app (resolvedGraphFlat f) ≪≫
      bimoduleResolutionDerivedIso (graph f))

def graphTensorDerivedIso (f g : A ⟶ A) :
    (toDerivedBimodule A A).obj (graph f) ⊗ (toDerivedBimodule A A).obj (graph g) ≅
      (toDerivedBimodule A A).obj (graph (g ≫ f)) := by
  let Q := toDerivedBimodule A A
  let q := tensorMap (A := A) (B := A) (C := A)
    (bimoduleResolutionMap (graph f)) (bimoduleResolutionMap (graph g))
  have hq : QuasiIso q.hom := tensorMap_quasiIso_of_leftKFlat _ _
    (bimoduleResolution_quasiIso (graph f)) (bimoduleResolution_quasiIso (graph g))
    (bimoduleResolution_kFlat (graph g)).1 (graph_left_kFlat g)
  letI : IsIso (Q.map q) := (toDerivedBimodule_map_isIso_iff A A q).2 hq
  exact derivedTensorResolutionIso A (graph f) (graph g) ≪≫
    asIso (Q.map q) ≪≫ Q.mapIso (graphCompositionIso g f)

end
end MaoLuDPicTwists
