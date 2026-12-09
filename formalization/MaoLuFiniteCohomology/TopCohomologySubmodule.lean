import MaoLuFiniteCohomology.BoundedModel
import MaoLuFiniteCohomology.ResidueFinite

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits DGAlgebra HomologicalComplex
open MaoLuDG MaoLuExt MaoLuFieldModels
noncomputable section
variable {k : Type} [Field k] {D : DGData k}

def topHomologySection (M : LeftModule (dgAlgebra D)) :
    M.X.homology 0 ⟶ M.X.X 0 := homologySection M.X 0 ≫ M.X.iCycles 0

def topHomologyProjection (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) :
    M.X.X 0 ⟶ M.X.homology 0 :=
  (M.X.iCyclesIso 0 1 (by simp) ((hM 1 (by omega)).eq_of_tgt _ _)).inv ≫ M.X.homologyπ 0

theorem topHomologySection_projection (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) :
    topHomologySection M ≫ topHomologyProjection M hM = 𝟙 _ := by
  simp only [topHomologySection, topHomologyProjection, Category.assoc,
    HomologicalComplex.iCyclesIso_hom_inv_id_assoc, homologySection_comp]

theorem topHomologySection_injective (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) :
    Function.Injective (topHomologySection M) := by
  intro x y h
  have hx := congrArg (fun f : M.X.homology 0 ⟶ M.X.homology 0 => f x) (topHomologySection_projection M hM)
  have hy := congrArg (fun f : M.X.homology 0 ⟶ M.X.homology 0 => f y) (topHomologySection_projection M hM)
  exact hx.symm.trans ((congrArg (topHomologyProjection M hM) h).trans hy)

def topCohomologySubmodule (M : LeftModule (dgAlgebra D)) : DGSubmodule M :=
  originalTail M 0 (LinearMap.range (topHomologySection M).hom)

theorem topCohomologySubmodule_supported (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) (q : ℤ) (hq : q ≠ 0) :
    IsZero ((topCohomologySubmodule M).toModule.X.X q) := by
  apply ModuleCat.isZero_iff_subsingleton.2
  by_cases hp : 0 < q
  · haveI : Subsingleton (M.X.X q) := ModuleCat.isZero_iff_subsingleton.1 (hM q hp)
    exact ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
  · have he (y : M.X.X q) (hy : y ∈ (topCohomologySubmodule M).component q) : y = 0 := by
      change y ∈ (originalTail M 0 (LinearMap.range (topHomologySection M).hom)).component q at hy
      rwa [originalTail_below _ _ _ (show q < 0 by omega), Submodule.mem_bot] at hy
    exact ⟨fun x y => Subtype.ext ((he x.val x.property).trans (he y.val y.property).symm)⟩

theorem topCohomologySubmodule_zero_finite (M : LeftModule (dgAlgebra D))
    (hfin : Module.Finite k (M.X.homology 0)) :
    Module.Finite k ((topCohomologySubmodule M).toModule.X.X 0) := by
  letI := hfin
  change Module.Finite k (LinearMap.range (topHomologySection M).hom)
  infer_instance

def topCohomologyRangeEquiv (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) :
    M.X.homology 0 ≃ₗ[k] (topCohomologySubmodule M).toModule.X.X 0 :=
  LinearEquiv.ofInjective (topHomologySection M).hom (topHomologySection_injective M hM)

end
end MaoLuFiniteCohomology

