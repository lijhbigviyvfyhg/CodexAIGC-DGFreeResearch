import MaoLuPicardTransport.ObjectTensor

namespace MaoLuPicardTransport
open CategoryTheory MonoidalCategory DGAlgebra
open MaoLuDerivedPairs MaoLuCoherence
noncomputable section
universe u
variable {k : Type u} [Field k]

def ModelEnd (A : DGAlgebra.Algebra k) := FlatDerivedBimodule (A,A)

instance modelEndCategory (A : DGAlgebra.Algebra k) : Category (ModelEnd A) :=
  inferInstanceAs (Category (FlatDerivedBimodule (A,A)))

instance modelEndMonoidal (A : DGAlgebra.Algebra k) : MonoidalCategory (ModelEnd A) := by
  letI : Bicategory (BimoduleAlgebra k) := derivedBicategory
  exact inferInstanceAs (MonoidalCategory (EndMonoidal (⟨A⟩ : BimoduleAlgebra k)))

abbrev ModelDPic (A : DGAlgebra.Algebra k) := (Skeleton (ModelEnd A))ˣ

def modelEndEquivalence (A : DGAlgebra.Algebra k) :
    ModelEnd A ≌ MaoLuDerivedTensor.FlatDerivedBimodule A := endoFlatComparison A

def modelEndUnitIso (A : DGAlgebra.Algebra k) :
    (modelEndEquivalence A).functor.obj (𝟙_ (ModelEnd A)) ≅
      𝟙_ (MaoLuDerivedTensor.FlatDerivedBimodule A) :=
  (endoFlatComparisonFactors A).app (flatUnit A)

def modelEndTensorIso (A : DGAlgebra.Algebra k) (M N : ModelEnd A) :
    (modelEndEquivalence A).functor.obj (M ⊗ N) ≅
      (modelEndEquivalence A).functor.obj M ⊗ (modelEndEquivalence A).functor.obj N := by
  rcases M with ⟨⟨M⟩⟩
  rcases N with ⟨⟨N⟩⟩
  exact (endoFlatComparisonFactors A).app ((flatTensor A A A).obj (M,N)) ≪≫
    (Functor.Monoidal.μIso (MaoLuDerivedTensor.toFlatDerived A) M N).symm ≪≫
    tensorIso ((endoFlatComparisonFactors A).app M).symm ((endoFlatComparisonFactors A).app N).symm

def modelPicardToActual (A : DGAlgebra.Algebra k) : ModelDPic A ≃* MaoLuDerivedTensor.DPic A :=
  (Units.mapEquiv (skeletonObjectMonoidEquiv (modelEndEquivalence A)
    (modelEndUnitIso A) (modelEndTensorIso A))).trans
      (MaoLuEnvelope.picardGroupEquiv (MaoLuDerivedTensor.flatBimoduleDerivedEquivalence A))

theorem modelPicardToActual_class (A : DGAlgebra.Algebra k) (x : ModelDPic A) :
    (modelPicardToActual A x).val=
      toSkeleton ((flatBimoduleDerivedEquivalence (A,A)).functor.obj x.val.out) := by
  change (MaoLuDerivedTensor.flatBimoduleDerivedEquivalence A).functor.mapSkeleton.obj
    ((modelEndEquivalence A).functor.mapSkeleton.obj x.val)=_
  rw [skeletonMap_comp]
  exact congr_toSkeleton_of_iso ((endoActualComparison A).app x.val.out)

def modelPicardMoritaEquiv {A B : DGAlgebra.Algebra k}
    (M : FlatDerivedBimodule (A,B)) (N : FlatDerivedBimodule (B,A))
    (e : ((explicitCurriedTensor A B A).obj M).obj N ≅
      (toFlatDerived (A,A)).obj (flatUnit A))
    (f : ((explicitCurriedTensor B A B).obj N).obj M ≅
      (toFlatDerived (B,B)).obj (flatUnit B)) : ModelDPic A ≃* ModelDPic B := by
  letI : Bicategory (BimoduleAlgebra k) := derivedBicategory
  exact picardGroupEquiv (B := BimoduleAlgebra k) (A := ⟨A⟩) (C := ⟨B⟩) M N e f

theorem modelPicardMoritaEquiv_val {A B : DGAlgebra.Algebra k}
    (M : FlatDerivedBimodule (A,B)) (N : FlatDerivedBimodule (B,A))
    (e : ((explicitCurriedTensor A B A).obj M).obj N ≅ (toFlatDerived (A,A)).obj (flatUnit A))
    (f : ((explicitCurriedTensor B A B).obj N).obj M ≅ (toFlatDerived (B,B)).obj (flatUnit B))
    (x : ModelDPic A) :
    (modelPicardMoritaEquiv (A := A) (B := B) M N e f x).val=
      toSkeleton (C := ModelEnd B) (((explicitCurriedTensor B A B).obj N).obj
        (((explicitCurriedTensor A A B).obj x.val.out).obj M)) := by
  letI : Bicategory (BimoduleAlgebra k) := derivedBicategory
  exact picardMonoidEquiv_apply (B := BimoduleAlgebra k) (A := ⟨A⟩) (C := ⟨B⟩) M N e f x.val

def DPicEquivOfInverseBimodules {A B : DGAlgebra.Algebra k}
    (M : FlatDerivedBimodule (A,B)) (N : FlatDerivedBimodule (B,A))
    (e : ((explicitCurriedTensor A B A).obj M).obj N ≅
      (toFlatDerived (A,A)).obj (flatUnit A))
    (f : ((explicitCurriedTensor B A B).obj N).obj M ≅
      (toFlatDerived (B,B)).obj (flatUnit B)) :
    MaoLuDerivedTensor.DPic A ≃* MaoLuDerivedTensor.DPic B :=
  (modelPicardToActual A).symm.trans
    ((modelPicardMoritaEquiv (A := A) (B := B) M N e f).trans (modelPicardToActual B))

end
end MaoLuPicardTransport
