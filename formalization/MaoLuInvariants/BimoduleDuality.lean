import MaoLuInvariants.Frobenius

namespace MaoLuInvariants
open MaoLuExt MaoLuDG
noncomputable section
universe u v
variable {R : Type u} {E : Type v} [CommRing R] [Ring E] [Algebra R E]

/-- The two-sided intertwining identity for the standard dual bimodule action
`(a • f • b)(y) = f(b*y*a)`. This is ordinary Frobenius bimodule duality,
not derived duality of the diagonal DG bimodule. -/
theorem SymmetricFrobeniusData.bimodule_pairing
    (S : SymmetricFrobeniusData (R:=R) (E:=E)) (a x b y : E) :
    tracePairing S.trace (a*x*b) y=tracePairing S.trace x (b*y*a) := by
  change S.trace ((a*x*b)*y)=S.trace (x*(b*y*a))
  calc
    S.trace ((a*x*b)*y)=S.trace (a*(x*b*y)) := by simp only [mul_assoc]
    _=S.trace ((x*b*y)*a) := S.cyclic _ _
    _=S.trace (x*(b*y*a)) := by simp only [mul_assoc]

theorem extDuality1_bimodule (k : Type) [Field k]
    (a x b y : ExtZero (data1 k)) :
    extDuality1 k (a*x*b) y=extDuality1 k x (b*y*a) :=
  (extFrobenius1 k).bimodule_pairing a x b y

theorem extDuality2_bimodule (k : Type) [Field k]
    (a x b y : ExtZero (data2 k)) :
    extDuality2 k (a*x*b) y=extDuality2 k x (b*y*a) :=
  (extFrobenius2 k).bimodule_pairing a x b y

end
end MaoLuInvariants
