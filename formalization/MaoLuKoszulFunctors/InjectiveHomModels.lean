import MaoLuKoszulFunctors.DerivedHomModels
import DGAlgebra.ModuleHomQuasiIso

namespace MaoLuKoszulFunctors
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem homOpPrecomp_quasiIso (M : Bimod A B) (hM : IsKInjective (leftUnderlying M))
    {P P' : LeftModule A} (f : P' ⟶ P) (hf : IsQuasiIso f) :
    IsQuasiIso (homOpPrecomp M f) :=
  moduleHomPrecomp_quasiIso f hf (leftUnderlying M) hM

/-- K-injectivity of the actual target bimodule computes the derived Hom on
every source without forgetting the opposite algebra action. -/
def derivedHomOpOnInjective (M : Bimod A B) (hM : IsKInjective (leftUnderlying M))
    (P : LeftModule A) :
    (derivedHomOpFunctor M).obj (Opposite.op ((toDerived A).obj P)) ≅
      (toDerived (opposite B)).obj (homOpGradedAction M P).toModule := by
  let ρ := moduleKProjectiveResolution P
  letI := (toDerived_map_isIso_iff A ρ.map).2 ρ.quasiIso
  letI := (toDerived_map_isIso_iff (opposite B) (homOpPrecomp M ρ.map)).2
    (homOpPrecomp_quasiIso M hM ρ.map ρ.quasiIso)
  exact (derivedHomOpFunctor M).mapIso (asIso ((toDerived A).map ρ.map)).op ≪≫
    derivedHomOpOnProjective M ρ.source ρ.projective ≪≫
      (asIso ((toDerived (opposite B)).map (homOpPrecomp M ρ.map))).symm

end
end MaoLuKoszulFunctors
