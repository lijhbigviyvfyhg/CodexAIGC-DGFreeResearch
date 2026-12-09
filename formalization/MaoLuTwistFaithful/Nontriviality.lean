import MaoLuTwistFaithful.Injectivity

namespace MaoLuTwistFaithful
open MaoLu41 MaoLuDPicTwists
noncomputable section
variable (k : Type) [Field k]

theorem u1_one_ne_identity : (u1 (1 : k) : G1 k) ≠ 1 := by
  intro h
  have hx := congrArg (fun g : G1 k => g.x 0) h
  exact one_ne_zero hx

theorem u2_one_ne_identity : (u2 (1 : k) 1 : G2 k) ≠ 1 := by
  intro h
  have hx := congrArg (fun g : G2 k => g.x 0) h
  exact one_ne_zero hx

theorem matrixTwist1_nontrivial : matrixTwist1 k (u1 1) ≠ 1 := by
  intro h
  apply u1_one_ne_identity k
  apply matrixTwist1_injective k
  simpa only [map_one] using h

theorem matrixTwist2_nontrivial : matrixTwist2 k (u2 1 1) ≠ 1 := by
  intro h
  apply u2_one_ne_identity k
  apply matrixTwist2_injective k
  simpa only [map_one] using h

theorem endMatrixTwist1_nontrivial : endMatrixTwist1 k (u1 1) ≠ 1 := by
  intro h
  apply u1_one_ne_identity k
  apply endMatrixTwist1_injective k
  simpa only [map_one] using h

theorem endMatrixTwist2_nontrivial : endMatrixTwist2 k (u2 1 1) ≠ 1 := by
  intro h
  apply u2_one_ne_identity k
  apply endMatrixTwist2_injective k
  simpa only [map_one] using h

end
end MaoLuTwistFaithful
