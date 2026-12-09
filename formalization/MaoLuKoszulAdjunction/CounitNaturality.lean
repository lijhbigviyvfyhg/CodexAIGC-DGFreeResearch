import MaoLuKoszulAdjunction.CounitEvaluation

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem counterUnit_naturality (M : Bimod A B) {L L' : LeftModule (opposite B)} (f : L ⟶ L') :
    f ≫ counterUnit M L' = counterUnit M L ≫
      homOpPrecomp M ((strictReverseHomFunctor M).map f.op) := by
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
  change ((counterUnit M L').hom.f r (f.hom.f r x)).val.v j q h z =
    ((Cochain.ofHom ((strictReverseHomFunctor M).map f.op).hom).comp
      ((counterUnit M L).hom.f r x).val (zero_add r)).v j q h z
  rw [counterUnit_evaluate,Cochain.comp_v _ _ (zero_add r) j j q (add_zero j) h]
  change (r*j).negOnePow • z.val.v r q (by omega) (f.hom.f r x) =
    ((counterUnit M L).hom.f r x).val.v j q h
      (moduleCochainComp (strictMapToModuleCocycle f).val z (zero_add j))
  rw [counterUnit_evaluate]
  change (r*j).negOnePow • z.val.v r q (by omega) (f.hom.f r x) =
    (r*j).negOnePow • ((Cochain.ofHom f.hom).comp z.val (zero_add j)).v r q (by omega) x
  rw [Cochain.comp_v _ _ (zero_add j) r r q (add_zero r) (by omega)]
  rfl

def strictHomCounit (M : Bimod A B) :
    strictReverseHomFunctor M ⋙ (homOpContravariant M).rightOp ⟶
      𝟭 ((LeftModule (opposite B))ᵒᵖ) where
  app L := (counterUnit M L.unop).op
  naturality L L' f := by
    apply Quiver.Hom.unop_inj
    exact (counterUnit_naturality M f.unop).symm

end
end MaoLuKoszulAdjunction
