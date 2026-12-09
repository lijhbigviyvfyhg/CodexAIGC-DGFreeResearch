import MaoLuPicardTransport.ModelDPic

namespace MaoLuPicardTransport
open CategoryTheory
open scoped Bicategory
noncomputable section
universe w v u

theorem picardMonoidEquiv_identity {B : Type u} [Bicategory.{w,v} B]
    (A : B) (x : Skeleton (A ⟶ A)) :
    picardMonoidEquiv (𝟙 A) (𝟙 A) (Bicategory.leftUnitor (𝟙 A))
      (Bicategory.leftUnitor (𝟙 A)) x=x := by
  rw [picardMonoidEquiv_apply]
  exact (congr_toSkeleton_of_iso
    (Bicategory.leftUnitor (B := B) (x.out ≫ 𝟙 A) ≪≫
      Bicategory.rightUnitor (B := B) x.out)).trans (Quotient.out_eq x)

open DGAlgebra MaoLuDerivedPairs MaoLuCoherence
variable {k : Type u} [Field k]

def modelUnit (A : DGAlgebra.Algebra k) : FlatDerivedBimodule (A,A) :=
  (toFlatDerived (A,A)).obj (flatUnit A)

def selfMoritaModelEquiv (A : DGAlgebra.Algebra k) : ModelDPic A ≃* ModelDPic A :=
  modelPicardMoritaEquiv (A := A) (B := A) (modelUnit A) (modelUnit A)
    ((explicitLeftUnitorNatIso A A).app (modelUnit A))
    ((explicitLeftUnitorNatIso A A).app (modelUnit A))

theorem selfMoritaModelEquiv_apply (A : DGAlgebra.Algebra k) (x : ModelDPic A) :
    selfMoritaModelEquiv A x=x := by
  letI : Bicategory (BimoduleAlgebra k) := derivedBicategory
  apply Units.ext
  exact picardMonoidEquiv_identity (B := BimoduleAlgebra k) (⟨A⟩ : BimoduleAlgebra k) x.val

def actualSelfMorita (A : DGAlgebra.Algebra k) : MaoLuDerivedTensor.DPic A ≃* MaoLuDerivedTensor.DPic A :=
  DPicEquivOfInverseBimodules (A := A) (B := A) (modelUnit A) (modelUnit A)
    ((explicitLeftUnitorNatIso A A).app (modelUnit A))
    ((explicitLeftUnitorNatIso A A).app (modelUnit A))

theorem actualSelfMorita_apply (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A) :
    actualSelfMorita A x=x := by
  change modelPicardToActual A (selfMoritaModelEquiv A ((modelPicardToActual A).symm x))=x
  rw [selfMoritaModelEquiv_apply]
  exact (modelPicardToActual A).apply_symm_apply x

end
end MaoLuPicardTransport
