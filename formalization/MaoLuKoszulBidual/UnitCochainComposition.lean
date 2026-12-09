import MaoLuDoubleCentralizer.LeftOperatorEvaluation

namespace MaoLuKoszulBidual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuDual
open CochainComplex.HomComplex MaoLuDoubleCentralizer MaoLuBimod
open MaoLuDG MaoLuResolution MaoLuExt
noncomputable section
variable {k : Type} [CommRing k]

theorem residueEvaluate_comp {K L : Complex k} {i j q : ℤ} (h : i+j=q)
    (f : Cochain (trivialComplex k) K j) (g : Cochain K L i) :
    cochainEvaluateResidueOne L q (f.comp g (by omega)) =
      g.v j q (by omega) (cochainEvaluateResidueOne K j f) := by
  change (f.comp g (by omega)).v 0 q (zero_add q) residueOne = _
  rw [Cochain.comp_v _ _ (by omega) 0 j q (by omega) (by omega)]
  rfl

theorem vectorAction_gradedCell {D : DGData k} {n : ℕ} (S : FiniteSemiFree D n)
    (i j q : ℤ) (h : i+j=q) (c : Fin n) (a : zAlgPiece k i) (b : zAlgPiece k j) :
    homogeneousAction (vectorModule S) i j q h a (gradedCell j c b) =
      gradedCell q c (mulElem (dgAlgebra D) i j q h a b) := by
  have he := homogeneousAction_assoc (dgAlgebra D) (vectorModule S)
    i j 0 q j q h (add_zero j) (by omega) a b (basisVector c)
  rw [vector_action_basis,vector_action_basis] at he
  exact he.symm

end
end MaoLuKoszulBidual
