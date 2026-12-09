import MaoLuFullEvaluation.UnitComparisons

namespace MaoLuFullEvaluation
open CategoryTheory DGAlgebra MaoLuKoszulEvaluation
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def moduleResolvedEvaluation (P : Bimod B A) {Q : LeftModule A} {N : LeftModule B}
    (q : Q ⟶ (bimoduleHomModuleFunctor P).obj N) :
    (bimoduleTensorModuleFunctor P).obj Q ⟶ N :=
  (bimoduleTensorModuleFunctor P).map q ≫ (bimoduleTensorHomAdjunction P).counit.app N

theorem unit_comp_Hom_evaluation (P : Bimod B A) {Q : LeftModule A} {N : LeftModule B}
    (q : Q ⟶ (bimoduleHomModuleFunctor P).obj N) :
    (bimoduleTensorHomAdjunction P).unit.app Q ≫
      (bimoduleHomModuleFunctor P).map (moduleResolvedEvaluation P q) = q := by
  rw [moduleResolvedEvaluation, Functor.map_comp, ← Category.assoc]
  have hn : (bimoduleTensorHomAdjunction P).unit.app Q ≫
      (bimoduleHomModuleFunctor P).map ((bimoduleTensorModuleFunctor P).map q) =
      q ≫ (bimoduleTensorHomAdjunction P).unit.app ((bimoduleHomModuleFunctor P).obj N) :=
    ((bimoduleTensorHomAdjunction P).unit.naturality q).symm
  rw [hn, Category.assoc, (bimoduleTensorHomAdjunction P).right_triangle_components, Category.comp_id]

theorem Hom_evaluation_quasiIso (P : Bimod B A) {Q : LeftModule A} {N : LeftModule B}
    (q : Q ⟶ (bimoduleHomModuleFunctor P).obj N) (hq : IsQuasiIso q)
    (hunit : IsQuasiIso ((bimoduleTensorHomAdjunction P).unit.app Q)) :
    IsQuasiIso ((bimoduleHomModuleFunctor P).map (moduleResolvedEvaluation P q)) := by
  apply (toDerived_map_isIso_iff A _).1
  letI := (toDerived_map_isIso_iff A _).2 hunit
  letI := (toDerived_map_isIso_iff A _).2 hq
  exact IsIso.of_isIso_fac_left (by rw [← Functor.map_comp, unit_comp_Hom_evaluation])

end
end MaoLuFullEvaluation
