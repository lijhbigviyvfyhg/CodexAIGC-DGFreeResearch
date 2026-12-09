import MaoLuKoszulBidual.BidualActions

namespace MaoLuKoszulBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def strictDoubleHomFunctor (M : Bimod A B) : LeftModule A ⥤ LeftModule A :=
  (homOpContravariant M).rightOp ⋙ homOpContravariant (oppositeBimodule M) ⋙
    restrictScalars (oppositeInvolution A).inv

theorem strictDoubleHomFunctor_obj (M : Bimod A B) (N : LeftModule A) :
    (strictDoubleHomFunctor M).obj N = strictDoubleHomModule M N := rfl

theorem strictDoubleHomFunctor_map_hom (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    ((strictDoubleHomFunctor M).map f).hom =
      moduleHomPrecomp (homOpPrecomp M f) (leftUnderlying (oppositeBimodule M)) := rfl

theorem bidualEvaluation_naturality (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    f ≫ bidualEvaluation M N' = bidualEvaluation M N ≫ (strictDoubleHomFunctor M).map f := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext r
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Cochain.ext
  intro j q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (r*j).negOnePow • z.val.v r q (by omega) (f.hom.f r x) =
    ((Cochain.ofHom (homOpPrecomp M f).hom).comp (bidualValueCochain M N r x)
      (zero_add r)).v j q h z
  rw [Cochain.comp_v _ _ (zero_add r) j j q (add_zero j) h]
  change (r*j).negOnePow • z.val.v r q (by omega) (f.hom.f r x) =
    (r*j).negOnePow • ((Cochain.ofHom f.hom).comp z.val (zero_add j)).v r q (by omega) x
  rw [Cochain.comp_v _ _ (zero_add j) r r q (add_zero r) (by omega)]
  rfl

/-- The actual signed bidual evaluation, natural in every strict DG module. -/
def strictBidualUnit (M : Bimod A B) : 𝟭 (LeftModule A) ⟶ strictDoubleHomFunctor M where
  app N := bidualEvaluation M N
  naturality _ _ f := bidualEvaluation_naturality M f

end
end MaoLuKoszulBidual
