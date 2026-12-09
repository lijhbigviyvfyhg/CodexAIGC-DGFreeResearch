import MaoLuShiftTwists.ProductHom
import MaoLuShiftTwists.TwistedDegree

namespace MaoLuShiftTwists
open CategoryTheory DGAlgebra MaoLuKoszulDual
open MaoLuBimod MaoLuDerivedTensor MaoLuDPicTwists MaoLuCentralBimod MaoLuTwistFaithful
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] [Nontrivial S]

theorem shiftAutPicard_injective : Function.Injective (shiftAutPicard (k := k) (S := S)) := by
  intro p q h
  have hc := (shiftAutPicard_class p.1.toAdd p.2).symm.trans
    ((congrArg Units.val h).trans (shiftAutPicard_class q.1.toAdd q.2))
  obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp hc
  have hn : p.1 = q.1 := Multiplicative.ext (rightTwistedShift_degree p.2 q.2 p.1.toAdd q.1.toAdd e)
  apply Prod.ext hn
  have ha : shiftPicard (k := k) (S := S) q.1 * algebraAutPicard k S p.2 =
      shiftPicard (k := k) (S := S) q.1 * algebraAutPicard k S q.2 :=
    (congrArg (fun z => shiftPicard (k := k) (S := S) z * algebraAutPicard k S p.2) hn).symm.trans h
  exact algebraAutPicard_injective k S (mul_left_cancel ha)

end
end MaoLuShiftTwists
