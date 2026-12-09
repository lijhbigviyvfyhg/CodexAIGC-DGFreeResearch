import MaoLuInvariants.LocalStructure
import MaoLuInvariants.ExtAutomorphisms
import Mathlib.RingTheory.LocalRing.RingHom.Basic

namespace MaoLuInvariants
open MaoLuExt MaoLuDG
noncomputable section
variable (k : Type) [Field k]

theorem ext_local1 : IsLocalRing (ExtZero (data1 k)) := by
  letI := truncated3_local (k:=k)
  exact (extPresentation1 k).toRingEquiv.isLocalRing

theorem ext_local2 : IsLocalRing (ExtZero (data2 k)) := by
  letI := truncated4_local (k:=k)
  exact (extPresentation2 k).toRingEquiv.isLocalRing

theorem ext_commutative1 (x y : ExtZero (data1 k)) : x*y=y*x := by
  apply (extPresentation1 k).symm.injective
  simpa only [map_mul] using mul_comm ((extPresentation1 k).symm x) ((extPresentation1 k).symm y)

theorem ext_commutative2 (x y : ExtZero (data2 k)) : x*y=y*x := by
  apply (extPresentation2 k).symm.injective
  simpa only [map_mul] using mul_comm ((extPresentation2 k).symm x) ((extPresentation2 k).symm y)

end
end MaoLuInvariants
