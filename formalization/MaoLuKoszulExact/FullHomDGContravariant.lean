import MaoLuKoszulExact.ReuseContraBasic
import MaoLuKoszulPerfect.HomogeneousComposition

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDual MaoLuKoszulFunctors MaoLuKoszulPerfect
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- The actual full-action Koszul Hom functor is enriched on every homogeneous cochain. -/
def fullHomDGContravariant (M : Bimod A B) : ModuleDGContravariantToModule A (opposite B) where
  toFunctor := homOpContravariant M
  mapCochain N N' n := homogeneousPrecompLinear M N' N n
  map_ofHom f := by
    apply Subtype.ext
    exact moduleHomPrecompHomogeneous_ofHom f (leftUnderlying M)
  map_comp f g h := homogeneousPrecomp_comp M f g h
  map_differential f := homOpPrecompHomogeneous_d M f

end
end MaoLuKoszulExact
