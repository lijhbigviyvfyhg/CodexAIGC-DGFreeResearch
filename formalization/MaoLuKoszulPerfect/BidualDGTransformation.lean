import MaoLuKoszulPerfect.DGTransformation
import MaoLuKoszulPerfect.EvaluationHomogeneous

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def bidualDGTransformation (M : Bimod A B) :
    DGTransformation (underlyingDGFunctor A) (doubleHomDGFunctor M) where
  toNatTrans := {
    app N := (bidualEvaluation M N).hom
    naturality := fun {N N'} f =>
      congrArg (fun g : N ⟶ strictDoubleHomModule M N' => g.hom) (bidualEvaluation_naturality M f) }
  homogeneous f := bidualEvaluation_homogeneous_naturality M f

end
end MaoLuKoszulPerfect
