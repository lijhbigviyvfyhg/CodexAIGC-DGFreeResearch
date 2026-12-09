import MaoLuDPicTwists.GraphUnits

namespace MaoLuDPicTwists
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open MaoLuBimod MaoLuDerivedTensor MaoLuQuasiIsoPicard
noncomputable section
universe u
variable {k : Type u} [Field k] (A : DGAlgebra.Algebra k)

def dgAutClass (e : Aut A) : DPic A := graphClass e.hom (algebraIso_quasiIso e)

def dgAutPicard : Aut A →* DPic A where
  toFun := dgAutClass A
  map_one' := by
    apply Units.ext
    change (graphClass (𝟙 A) (algebraIso_quasiIso (1 : Aut A))).val=(1 : Skeleton (DerivedBimodule A A))
    rw [graphClass_val,Skeleton.one_eq]
    exact congr_toSkeleton_of_iso
      ((toDerivedBimodule A A).mapIso (graphIdIso A) ≪≫ (derivedTensorUnitIso A).symm)
  map_mul' f g := by
    apply Units.ext
    change (graphClass (f*g).hom (algebraIso_quasiIso (f*g))).val=
      (graphClass f.hom (algebraIso_quasiIso f)).val*(graphClass g.hom (algebraIso_quasiIso g)).val
    rw [graphClass_val,graphClass_val,graphClass_val,←Skeleton.toSkeleton_tensorObj]
    exact (congr_toSkeleton_of_iso (graphTensorDerivedIso f.hom g.hom)).symm

theorem dgAutPicard_class (e : Aut A) :
    (dgAutPicard A e).val=toSkeleton ((toDerivedBimodule A A).obj (graph e.hom)) :=
  graphClass_val e.hom (algebraIso_quasiIso e)

end
end MaoLuDPicTwists
