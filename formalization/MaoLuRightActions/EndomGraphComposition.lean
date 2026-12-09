import MaoLuDPicTwists.GraphComposition
import MaoLuTiltingAction.TensorBaseComputation
import MaoLuKoszulDual.ConstantAlgebraMap

namespace MaoLuRightActions
open CategoryTheory DGAlgebra MaoLuBimod MaoLuKoszulDual MaoLuQuasiIsoPicard MaoLuDPicTwists
noncomputable section
variable {k : Type} [Field k] {A B C : DGAlgebra.Algebra k}

/-- Actual derived graph composition for arbitrary DG algebra homomorphisms.
Only the regular left-module flatness of the right factor is used. -/
def derivedGraphCompositionIso (f : A⟶B) (g : B⟶C) :
    (MaoLuDerivedPairs.derivedTensor C B A).obj
      ((toDerivedBimodule C B).obj (graph g),(toDerivedBimodule B A).obj (graph f)) ≅
        (toDerivedBimodule C A).obj (graph (f≫g)) :=
  MaoLuTiltingAction.derivedCrossTensorOfLeftFlatIso C B A (graph g) (graph f) (graph_left_kFlat f) ≪≫
    (toDerivedBimodule C A).mapIso (graphCompositionIso f g)

variable {R S T U : Type} [CommRing R] [Ring S] [Ring T] [Ring U]
  [Algebra R S] [Algebra R T] [Algebra R U]

theorem constantAlgebraMap_comp (f : S→ₐ[R]T) (g : T→ₐ[R]U) :
    constantAlgebraMap (g.comp f)=constantAlgebraMap f≫constantAlgebraMap g := by
  apply (Mon_.forget (Complex R)).map_injective
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem constantAlgebraMap_id : constantAlgebraMap (AlgHom.id R S)=𝟙 (constantAlgebra (R := R) S) := by
  apply (Mon_.forget (Complex R)).map_injective
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

end
end MaoLuRightActions
