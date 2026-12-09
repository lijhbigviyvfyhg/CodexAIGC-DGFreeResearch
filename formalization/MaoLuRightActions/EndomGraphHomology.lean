import MaoLuRightActions.EndomGraphElements
import MaoLuTwistFaithful.ConstantHomology

namespace MaoLuRightActions
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt Limits
open MaoLuQuasiIsoPicard MaoLuBimod MaoLuTwistFaithful
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def graphHomologyIso (f : S →ₐ[R] S) :
    (bimoduleCohomology _ _ 0).obj (graph (constantAlgebraMap f)) ≅ ModuleCat.of R S :=
  constantHomologyZeroIso S

theorem graphHomology_left (f : S →ₐ[R] S) (s : S)
    (x : (bimoduleCohomology _ _ 0).obj (graph (constantAlgebraMap f))) :
    (graphHomologyIso f).hom
      ((leftCohomologyAction _ _ 0 (constantElement s)).app
        (graph (constantAlgebraMap f)) x) = s*(graphHomologyIso f).hom x := by
  have hn := constantHomologyMap_component
    ((leftElementAction _ _ (constantElement s)).app (graph (constantAlgebraMap f)))
  have hx := congrArg (fun z => z x) hn
  change ((homologyMap _ 0 ≫ (constantHomologyIso S 0).hom) x) = _ at hx
  change (((homologyMap _ 0 ≫ (constantHomologyIso S 0).hom) x) : zeroPiece (R := R) S 0).val = _
  rw [hx]
  exact graph_left_action_zero f s _

theorem graphHomology_right (f : S →ₐ[R] S) (s : S)
    (x : (bimoduleCohomology _ _ 0).obj (graph (constantAlgebraMap f))) :
    (graphHomologyIso f).hom
      ((rightCohomologyAction _ _ 0 (constantElement s)).app
        (graph (constantAlgebraMap f)) x) = (graphHomologyIso f).hom x*f s := by
  have hn := constantHomologyMap_component
    ((rightElementAction _ _ (constantElement s)).app (graph (constantAlgebraMap f)))
  have hx := congrArg (fun z => z x) hn
  change ((homologyMap _ 0 ≫ (constantHomologyIso S 0).hom) x) = _ at hx
  change (((homologyMap _ 0 ≫ (constantHomologyIso S 0).hom) x) : zeroPiece (R := R) S 0).val = _
  rw [hx]
  exact graph_right_action_zero f s _


end
end MaoLuRightActions
