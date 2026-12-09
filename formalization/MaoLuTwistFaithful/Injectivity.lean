import MaoLuTwistFaithful.GraphRigidity

namespace MaoLuTwistFaithful
open CategoryTheory DGAlgebra MaoLuKoszulDual MaoLuExt MaoLuQuasiIsoPicard
open MaoLuDPicTwists MaoLuInvariants MaoLu41
noncomputable section
variable (k S : Type) [Field k] [CommRing S] [Algebra k S]

theorem algebraAutPicard_injective : Function.Injective (algebraAutPicard k S) := by
  intro f g h
  have hv := congrArg (fun z => z.val) h
  change (dgAutPicard (constantAlgebra S) (constantAlgebraIso f)).val =
    (dgAutPicard (constantAlgebra S) (constantAlgebraIso g)).val at hv
  rw [dgAutPicard_class,dgAutPicard_class] at hv
  obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp hv
  exact algebraAut_eq_of_derivedGraphIso f g e

theorem matrixTwist1_injective : Function.Injective (matrixTwist1 k) := by
  intro f g h
  apply (truncatedAut1 k).injective
  apply algebraAutPicard_injective k (Truncated k 3)
  exact h

theorem matrixTwist2_injective : Function.Injective (matrixTwist2 k) := by
  intro f g h
  apply (truncatedAut2 k).injective
  apply algebraAutPicard_injective k (Truncated k 4)
  exact h

theorem endMatrixTwist1_injective : Function.Injective (endMatrixTwist1 k) := by
  intro f g h
  apply matrixTwist1_injective k
  simpa only [endMatrixTwist1_model] using congrArg (MaoLuQuasiIsoPicard.endDPicModel1 k) h

theorem endMatrixTwist2_injective : Function.Injective (endMatrixTwist2 k) := by
  intro f g h
  apply matrixTwist2_injective k
  simpa only [endMatrixTwist2_model] using congrArg (MaoLuQuasiIsoPicard.endDPicModel2 k) h

end
end MaoLuTwistFaithful
