import MaoLuResidueParameters

namespace MaoLuBimoduleBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulPerfect MaoLuKoszulAdjunction MaoLuKoszulFunctors MaoLuKoszulBidual
open MaoLuDG MaoLuExt MaoLuKoszulBimodules
noncomputable section
variable {R : Type} [CommRing R] {A B : DGAlgebra.Algebra R}
local instance bidualOrdinaryDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} R) :=
  HasDerivedCategory.standard _

/-- The actual canonical evaluation property is stable under genuine compact
retracts, with no injectivity assumption on the left-A target. -/
theorem unitProjective_compact (M : Bimod A B)
    (hM : IsQuasiIso (bidualEvaluation M (regularModule A)))
    (X : Derived A) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    unitProjectiveProperty M X := by
  obtain ⟨Y,hY,j,r,hjr⟩ := MaoLuFiniteCells.every_compact_DG_finiteCell_retract A X hX
  let τ := Functor.whiskerLeft (projectiveDerivedEmbedding A) (evaluationToDerived M)
  have hY' : IsIso (τ.app Y) := unitProjective_finiteCell M hM hY
  exact componentIso_of_retract τ j r hjr hY'

theorem strictBidualEvaluation_quasiIso_of_compact_projective (M : Bimod A B)
    (hM : IsQuasiIso (bidualEvaluation M (regularModule A))) (N : LeftModule A)
    (hN : IsKProjective N) (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived A).obj N)) :
    IsQuasiIso (bidualEvaluation M N) := by
  have hP := unitProjective_compact M hM ((toDerived A).obj N) hcompact
  have hH : unitHomotopyProperty M ((toModuleHomotopy A).obj N) :=
    (unitHomotopyProperty M).prop_of_iso (projectiveDerivedEmbeddingOnProjective N hN) hP
  exact (unitHomotopyProperty_iff M N).1 hH

theorem strictKoszulBidualEvaluation1_quasiIso (k : Type) [Field k]
    (N : LeftModule (dgAlgebra (data1 k))) (hN : IsKProjective N)
    (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (dgAlgebra (data1 k))).obj N)) :
    IsQuasiIso (bidualEvaluation (koszulBimodule1 k) N) :=
  strictBidualEvaluation_quasiIso_of_compact_projective (koszulBimodule1 k)
    (canonicalBidualRegular1_quasiIso k) N hN hcompact

theorem strictKoszulBidualEvaluation2_quasiIso (k : Type) [Field k]
    (N : LeftModule (dgAlgebra (data2 k))) (hN : IsKProjective N)
    (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (dgAlgebra (data2 k))).obj N)) :
    IsQuasiIso (bidualEvaluation (koszulBimodule2 k) N) :=
  strictBidualEvaluation_quasiIso_of_compact_projective (koszulBimodule2 k)
    (canonicalBidualRegular2_quasiIso k) N hN hcompact

end
end MaoLuBimoduleBidual
