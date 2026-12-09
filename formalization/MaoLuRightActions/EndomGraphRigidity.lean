import MaoLuRightActions.EndomGraphHomology
import MaoLuTwistFaithful.GraphRigidity

namespace MaoLuRightActions
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt Limits
open MaoLuQuasiIsoPicard MaoLuBimod MaoLuTwistFaithful
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def graphIntertwiner (f g : S →ₐ[R] S)
    (e : (toDerivedBimodule _ _).obj (graph (constantAlgebraMap f)) ≅
      (toDerivedBimodule _ _).obj (graph (constantAlgebraMap g))) :
    ModuleCat.of R S ≅ ModuleCat.of R S :=
  (graphHomologyIso f).symm ≪≫ cohomologyIsoOfDerivedIso _ _ 0 e ≪≫ graphHomologyIso g

theorem graph_left_action_inv (f : S →ₐ[R] S) (s x : S) :
    (leftCohomologyAction _ _ 0 (constantElement s)).app
      (graph (constantAlgebraMap f)) ((graphHomologyIso f).inv x) =
        (graphHomologyIso f).inv (s*x) := by
  have h := graphHomology_left f s ((graphHomologyIso f).inv x)
  rw [moduleIso_hom_inv_apply] at h
  have h' := congrArg (fun z => (graphHomologyIso f).inv z) h
  exact (moduleIso_inv_hom_apply (graphHomologyIso f) _).symm.trans h'

theorem graph_right_action_inv (f : S →ₐ[R] S) (s x : S) :
    (rightCohomologyAction _ _ 0 (constantElement s)).app
      (graph (constantAlgebraMap f)) ((graphHomologyIso f).inv x) =
        (graphHomologyIso f).inv (x*f s) := by
  have h := graphHomology_right f s ((graphHomologyIso f).inv x)
  rw [moduleIso_hom_inv_apply] at h
  have h' := congrArg (fun z => (graphHomologyIso f).inv z) h
  exact (moduleIso_inv_hom_apply (graphHomologyIso f) _).symm.trans h'

theorem graphIntertwiner_left (f g : S →ₐ[R] S)
    (e : (toDerivedBimodule _ _).obj (graph (constantAlgebraMap f)) ≅
      (toDerivedBimodule _ _).obj (graph (constantAlgebraMap g))) (s x : S) :
    (graphIntertwiner f g e).hom (s*x)=s*(graphIntertwiner f g e).hom x := by
  have h := cohomologyIso_intertwines _ _ 0 (leftCohomologyAction _ _ 0 (constantElement s)) e
  have hx := congrArg (fun z => (graphHomologyIso g).hom (z ((graphHomologyIso f).inv x))) h
  calc
    (graphIntertwiner f g e).hom (s*x) =
        (graphHomologyIso g).hom ((cohomologyIsoOfDerivedIso _ _ 0 e).hom
          ((leftCohomologyAction _ _ 0 (constantElement s)).app
            (graph (constantAlgebraMap f)) ((graphHomologyIso f).inv x))) :=
      congrArg (fun z => (graphHomologyIso g).hom ((cohomologyIsoOfDerivedIso _ _ 0 e).hom z))
        (graph_left_action_inv f s x).symm
    _ = (graphHomologyIso g).hom
        ((leftCohomologyAction _ _ 0 (constantElement s)).app
          (graph (constantAlgebraMap g))
          ((cohomologyIsoOfDerivedIso _ _ 0 e).hom ((graphHomologyIso f).inv x))) := hx
    _ = s*(graphIntertwiner f g e).hom x := graphHomology_left g s _

theorem graphIntertwiner_right (f g : S →ₐ[R] S)
    (e : (toDerivedBimodule _ _).obj (graph (constantAlgebraMap f)) ≅
      (toDerivedBimodule _ _).obj (graph (constantAlgebraMap g))) (s x : S) :
    (graphIntertwiner f g e).hom (x*f s)=(graphIntertwiner f g e).hom x*g s := by
  have h := cohomologyIso_intertwines _ _ 0 (rightCohomologyAction _ _ 0 (constantElement s)) e
  have hx := congrArg (fun z => (graphHomologyIso g).hom (z ((graphHomologyIso f).inv x))) h
  calc
    (graphIntertwiner f g e).hom (x*f s) =
        (graphHomologyIso g).hom ((cohomologyIsoOfDerivedIso _ _ 0 e).hom
          ((rightCohomologyAction _ _ 0 (constantElement s)).app
            (graph (constantAlgebraMap f)) ((graphHomologyIso f).inv x))) :=
      congrArg (fun z => (graphHomologyIso g).hom ((cohomologyIsoOfDerivedIso _ _ 0 e).hom z))
        (graph_right_action_inv f s x).symm
    _ = (graphHomologyIso g).hom
        ((rightCohomologyAction _ _ 0 (constantElement s)).app
          (graph (constantAlgebraMap g))
          ((cohomologyIsoOfDerivedIso _ _ 0 e).hom ((graphHomologyIso f).inv x))) := hx
    _ = (graphIntertwiner f g e).hom x*g s := graphHomology_right g s _

theorem algebraEnd_eq_of_derivedGraphIso (f g : S →ₐ[R] S)
    (e : (toDerivedBimodule _ _).obj (graph (constantAlgebraMap f)) ≅
      (toDerivedBimodule _ _).obj (graph (constantAlgebraMap g))) : f=g := by
  have h := commutative_twist_rigidity (f : S → S) g (graphIntertwiner f g e)
    (graphIntertwiner_left f g e) (graphIntertwiner_right f g e)
  exact AlgHom.ext (congrFun h)


end
end MaoLuRightActions
