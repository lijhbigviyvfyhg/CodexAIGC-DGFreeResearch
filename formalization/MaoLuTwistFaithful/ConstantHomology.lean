import MaoLuTwistFaithful.CohomologyActions
import MaoLuTwistFaithful.ConstantElements

namespace MaoLuTwistFaithful
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuQuasiIsoPicard MaoLuBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem constantHomologyMap_component (h : constantComplex (R := R) S ⟶ constantComplex S) :
    homologyMap h 0 ≫ (constantHomologyIso S 0).hom =
      (constantHomologyIso S 0).hom ≫ h.f 0 := by
  exact (ShortComplex.LeftHomologyMapData.ofZeros
    ((shortComplexFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).map h)
      rfl rfl rfl rfl).homologyMap_comm

def graphHomologyIso (f : S ≃ₐ[R] S) :
    (bimoduleCohomology _ _ 0).obj (graph (constantAlgebraIso f).hom) ≅ ModuleCat.of R S :=
  constantHomologyZeroIso S

theorem graphHomology_left (f : S ≃ₐ[R] S) (s : S)
    (x : (bimoduleCohomology _ _ 0).obj (graph (constantAlgebraIso f).hom)) :
    (graphHomologyIso f).hom
      ((leftCohomologyAction _ _ 0 (constantElement s)).app
        (graph (constantAlgebraIso f).hom) x) = s*(graphHomologyIso f).hom x := by
  have hn := constantHomologyMap_component
    ((leftElementAction _ _ (constantElement s)).app (graph (constantAlgebraIso f).hom))
  have hx := congrArg (fun z => z x) hn
  change ((homologyMap _ 0 ≫ (constantHomologyIso S 0).hom) x) = _ at hx
  change (((homologyMap _ 0 ≫ (constantHomologyIso S 0).hom) x) : zeroPiece (R := R) S 0).val = _
  rw [hx]
  exact graph_left_action_zero f s _

theorem graphHomology_right (f : S ≃ₐ[R] S) (s : S)
    (x : (bimoduleCohomology _ _ 0).obj (graph (constantAlgebraIso f).hom)) :
    (graphHomologyIso f).hom
      ((rightCohomologyAction _ _ 0 (constantElement s)).app
        (graph (constantAlgebraIso f).hom) x) = (graphHomologyIso f).hom x*f s := by
  have hn := constantHomologyMap_component
    ((rightElementAction _ _ (constantElement s)).app (graph (constantAlgebraIso f).hom))
  have hx := congrArg (fun z => z x) hn
  change ((homologyMap _ 0 ≫ (constantHomologyIso S 0).hom) x) = _ at hx
  change (((homologyMap _ 0 ≫ (constantHomologyIso S 0).hom) x) : zeroPiece (R := R) S 0).val = _
  rw [hx]
  exact graph_right_action_zero f s _

end
end MaoLuTwistFaithful
