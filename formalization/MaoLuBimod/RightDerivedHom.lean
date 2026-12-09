import MaoLuBimod.DerivedBimodule
import DGAlgebra.ModuleRHomExists

namespace MaoLuBimod
open CategoryTheory
noncomputable section
universe u v
variable {R : Type u} [CommRing R] {B : DGAlgebra.Algebra R}

/-- Right K-projectivity under the actual equivalence with left modules over the signed opposite. -/
def IsRightKProjective (M : DGAlgebra.RightModule B) : Prop :=
  DGAlgebra.IsKProjective (rightAsLeft M)

def rightResolutionSource (M : DGAlgebra.RightModule B) : DGAlgebra.RightModule B :=
  leftAsRight (DGAlgebra.moduleKProjectiveResolution (rightAsLeft M)).source

def rightResolutionMap (M : DGAlgebra.RightModule B) : rightResolutionSource M ⟶ M :=
  (leftAsRightFunctor B).map (DGAlgebra.moduleKProjectiveResolution (rightAsLeft M)).map ≫
    (rightLeftIso M).hom

theorem rightResolution_quasiIso (M : DGAlgebra.RightModule B) :
    QuasiIso (rightResolutionMap M).hom := by
  change QuasiIso
    ((DGAlgebra.moduleKProjectiveResolution (rightAsLeft M)).map.hom ≫ 𝟙 M.X)
  letI : QuasiIso (DGAlgebra.moduleKProjectiveResolution (rightAsLeft M)).map.hom :=
    (DGAlgebra.moduleKProjectiveResolution (rightAsLeft M)).quasiIso
  exact DGAlgebra.quasiIso_comp _ (𝟙 M.X)

theorem rightResolution_projective (M : DGAlgebra.RightModule B) :
    IsRightKProjective (rightResolutionSource M) := by
  let ρ := DGAlgebra.moduleKProjectiveResolution (rightAsLeft M)
  apply (DGAlgebra.isKProjective_iff _).2
  exact (DGAlgebra.homotopyKProjective (opposite B)).prop_of_iso
    ((DGAlgebra.toModuleHomotopy (opposite B)).mapIso (leftRightIso ρ.source).symm)
    ((DGAlgebra.isKProjective_iff _).1 ρ.projective)

def rightResolutionDerivedIso (M : DGAlgebra.RightModule B) :
    (toDerivedBimodule (DGAlgebra.baseAlgebra R) B).obj (rightResolutionSource M) ≅
      (toDerivedBimodule (DGAlgebra.baseAlgebra R) B).obj M := by
  haveI := (toDerivedBimodule_map_isIso_iff (DGAlgebra.baseAlgebra R) B (rightResolutionMap M)).2
    (rightResolution_quasiIso M)
  exact asIso ((toDerivedBimodule (DGAlgebra.baseAlgebra R) B).map (rightResolutionMap M))

variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

/-- The derived Hom bifunctor on the localization of right DG modules. -/
def rightRHom (B : DGAlgebra.Algebra R) :
    (DerivedRightModule B)ᵒᵖ ⥤ DerivedRightModule B ⥤ DerivedCategory (ModuleCat R) :=
  (derivedRightModuleEquivalence B).functor.op ⋙ DGAlgebra.RHom (opposite B) ⋙
    (Functor.whiskeringLeft (DerivedRightModule B) (DGAlgebra.Derived (opposite B))
      (DerivedCategory (ModuleCat R))).obj (derivedRightModuleEquivalence B).functor

end
end MaoLuBimod
