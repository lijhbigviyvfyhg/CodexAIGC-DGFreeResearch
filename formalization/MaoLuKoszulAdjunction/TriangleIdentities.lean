import MaoLuKoszulAdjunction.CounitNaturality

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem homLeftTriangle (M : Bimod A B) (N : LeftModule A) :
    counterUnit M (homOpGradedAction M N).toModule ≫
      homOpPrecomp M (bidualEvaluation M N) = 𝟙 (homOpGradedAction M N).toModule := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  apply Cochain.ext
  intro r t h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((Cochain.ofHom (bidualEvaluation M N).hom).comp
    ((counterUnit M (homOpGradedAction M N).toModule).hom.f q z).val (zero_add q)).v r t h x =
      z.val.v r t h x
  rw [Cochain.comp_v _ _ (zero_add q) r r t (add_zero r) h,Cochain.ofHom_v]
  change ((counterUnit M (homOpGradedAction M N).toModule).hom.f q z).val.v r t h
    ((bidualEvaluation M N).hom.f r x) = z.val.v r t h x
  rw [counterUnit_evaluate,bidualEvaluation_evaluate,smul_smul,mul_comm q r,
    Int.units_mul_self,one_smul]

theorem homRightTriangle (M : Bimod A B) (L : LeftModule (opposite B)) :
    bidualEvaluation M ((strictReverseHomFunctor M).obj (Opposite.op L)) ≫
      (strictReverseHomFunctor M).map (counterUnit M L).op =
        𝟙 ((strictReverseHomFunctor M).obj (Opposite.op L)) := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  apply Cochain.ext
  intro r t h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((Cochain.ofHom (counterUnit M L).hom).comp
    ((bidualEvaluation M ((strictReverseHomFunctor M).obj (Opposite.op L))).hom.f q z).val
      (zero_add q)).v r t h x = z.val.v r t h x
  rw [Cochain.comp_v _ _ (zero_add q) r r t (add_zero r) h,Cochain.ofHom_v]
  change ((bidualEvaluation M ((strictReverseHomFunctor M).obj (Opposite.op L))).hom.f q z).val.v
    r t h ((counterUnit M L).hom.f r x) = z.val.v r t h x
  rw [bidualEvaluation_evaluate,counterUnit_evaluate,smul_smul,mul_comm q r,
    Int.units_mul_self,one_smul]

end
end MaoLuKoszulAdjunction
