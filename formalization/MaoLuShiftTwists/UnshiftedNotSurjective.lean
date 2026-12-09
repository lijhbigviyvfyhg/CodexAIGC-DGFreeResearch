import MaoLuShiftTwists.MatrixEmbeddings

namespace MaoLuShiftTwists
open MaoLuDerivedTensor MaoLuDPicTwists MaoLuCentralBimod MaoLuQuasiIsoPicard MaoLuExt MaoLu41
noncomputable section
variable (k : Type) [Field k]

theorem shiftMatrix1_zero (g : G1 k) : shiftMatrix1 k (Multiplicative.ofAdd 0,g) = matrixTwist1 k g :=
  (shiftMatrix1_apply k _ g).trans
    ((congrArg (fun x => x * matrixTwist1 k g) (shiftPicard (k := k) (S := Truncated k 3)).map_one).trans (one_mul _))

theorem shiftMatrix2_zero (g : G2 k) : shiftMatrix2 k (Multiplicative.ofAdd 0,g) = matrixTwist2 k g :=
  (shiftMatrix2_apply k _ g).trans
    ((congrArg (fun x => x * matrixTwist2 k g) (shiftPicard (k := k) (S := Truncated k 4)).map_one).trans (one_mul _))

theorem shiftMatrix1_oneAut (z : Multiplicative ℤ) :
    shiftMatrix1 k (z,1) = shiftPicard (k := k) (S := Truncated k 3) z :=
  (shiftMatrix1_apply k z 1).trans
    ((congrArg (fun x => shiftPicard z * x) (matrixTwist1 k).map_one).trans (mul_one _))

theorem shiftMatrix2_oneAut (z : Multiplicative ℤ) :
    shiftMatrix2 k (z,1) = shiftPicard (k := k) (S := Truncated k 4) z :=
  (shiftMatrix2_apply k z 1).trans
    ((congrArg (fun x => shiftPicard z * x) (matrixTwist2 k).map_one).trans (mul_one _))

theorem matrixTwist1_not_surjective : ¬Function.Surjective (matrixTwist1 k) := by
  intro hs
  obtain ⟨g,hg⟩ := hs (shiftPicard (k := k) (S := Truncated k 3) (Multiplicative.ofAdd 1))
  have he := (shiftMatrix1_zero k g).trans (hg.trans (shiftMatrix1_oneAut k (Multiplicative.ofAdd 1)).symm)
  have hn := congrArg (fun p : Multiplicative ℤ × G1 k => p.1.toAdd) (shiftMatrix1_injective k he)
  exact (by decide : (0 : ℤ) ≠ 1) hn

theorem matrixTwist2_not_surjective : ¬Function.Surjective (matrixTwist2 k) := by
  intro hs
  obtain ⟨g,hg⟩ := hs (shiftPicard (k := k) (S := Truncated k 4) (Multiplicative.ofAdd 1))
  have he := (shiftMatrix2_zero k g).trans (hg.trans (shiftMatrix2_oneAut k (Multiplicative.ofAdd 1)).symm)
  have hn := congrArg (fun p : Multiplicative ℤ × G2 k => p.1.toAdd) (shiftMatrix2_injective k he)
  exact (by decide : (0 : ℤ) ≠ 1) hn

theorem endMatrixTwist1_not_surjective : ¬Function.Surjective (endMatrixTwist1 k) := by
  intro hs
  apply matrixTwist1_not_surjective k
  intro x
  obtain ⟨g,hg⟩ := hs ((endDPicModel1 k).symm x)
  refine ⟨g,?_⟩
  simpa only [endMatrixTwist1_model, MulEquiv.apply_symm_apply] using congrArg (endDPicModel1 k) hg

theorem endMatrixTwist2_not_surjective : ¬Function.Surjective (endMatrixTwist2 k) := by
  intro hs
  apply matrixTwist2_not_surjective k
  intro x
  obtain ⟨g,hg⟩ := hs ((endDPicModel2 k).symm x)
  refine ⟨g,?_⟩
  simpa only [endMatrixTwist2_model, MulEquiv.apply_symm_apply] using congrArg (endDPicModel2 k) hg

end
end MaoLuShiftTwists
