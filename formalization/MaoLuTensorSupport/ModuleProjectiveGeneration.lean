import DGAlgebra.ModuleKProjectiveResolution
import MaoLuTensorSupport.ModuleProjectiveCounit

universe u
open CategoryTheory HomologicalComplex Limits
open CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

namespace ModuleProjectiveGeneration
variable (P : ObjectProperty (ModuleHomotopyCategory A))
  [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
  (hcoprod : ∀ (S : Type u) (M : S → LeftModule A),
    (∀ s, P ((toModuleHomotopy A).obj (M s))) → P ((toModuleHomotopy A).obj (moduleCoproduct M)))
  (hregular : P ((toModuleHomotopy A).obj (regularModule A)))

include hregular in
theorem shiftRegular (n : ℤ) : P ((toModuleHomotopy A).obj (shiftModule (regularModule A) n)) :=
  P.prop_of_iso (((toModuleHomotopy A).commShiftIso n).symm.app (regularModule A))
    (P.le_shift n _ hregular)

include hcoprod hregular

theorem freeGraded {S : Type u} (degree : S → ℤ) :
    P ((toModuleHomotopy A).obj (freeGradedModule A degree)) := by
  let Q : S → LeftModule A := fun s => shiftModule (regularModule A) (-degree s)
  let e : moduleCoproduct Q ≅ freeGradedModule A degree :=
    (moduleCoproductIsColimit Q).coconePointUniqueUpToIso (freeGradedModule_isColimit A degree)
  exact P.prop_of_iso ((toModuleHomotopy A).mapIso e)
    (hcoprod S Q (fun s => shiftRegular P hregular (-degree s)))

theorem free {M : LeftModule A} (hM : IsFreeModule A M) : P ((toModuleHomotopy A).obj M) := by
  obtain ⟨S, degree, ⟨e⟩⟩ := hM
  exact P.prop_of_iso ((toModuleHomotopy A).mapIso e) (freeGraded P hcoprod hregular degree)

theorem cycleFree (M : LeftModule A) : P ((toModuleHomotopy A).obj (moduleCycleFree A M)) :=
  free P hcoprod hregular (isFreeModule_moduleCycleFree A M)

theorem resolutionStage (M : LeftModule A) (n : ℕ) :
    P ((toModuleHomotopy A).obj (moduleResolutionStage M n).source) := by
  induction n with
  | zero => exact cycleFree P hcoprod hregular M
  | succ n ih =>
      exact P.ext_of_isTriangulatedClosed₃
        (homotopyStandardTriangle (moduleResolutionCellAttaching (moduleResolutionStage M n).augmentation))
        (moduleStandardTriangle_distinguished _)
        (cycleFree P hcoprod hregular (moduleFiber (moduleResolutionStage M n).augmentation)) ih

theorem resolutionTelescope (M : LeftModule A) :
    P ((toModuleHomotopy A).obj (moduleResolutionTelescope M)) := by
  let Q := fun n : ULift.{u} ℕ => (moduleResolutionStage M n.down).source
  have hsum := hcoprod (ULift.{u} ℕ) Q (fun n => resolutionStage P hcoprod hregular M n.down)
  exact P.ext_of_isTriangulatedClosed₃
    (homotopyStandardTriangle (𝟙 (moduleSequenceSum (fun n => (moduleResolutionStage M n).source)) -
      moduleSequenceShift (fun n => (moduleResolutionStage M n).source) (moduleResolutionTransition M)))
    (moduleStandardTriangle_distinguished _) hsum hsum

theorem projective (M : LeftModule A) (hM : IsKProjective M) : P ((toModuleHomotopy A).obj M) := by
  let q := (toModuleHomotopy A).map (moduleResolutionTelescopeMap M)
  have hq : homotopyQuasiIsomorphisms A q :=
    (toModuleHomotopy_mem_quasiIso_iff A (moduleResolutionTelescopeMap M)).2
      (moduleResolutionTelescopeMap_quasiIso M)
  letI : IsIso q := (homotopyKProjective_quasiIso_iff_isIso A
    ((isKProjective_iff _).1 (isKProjective_moduleResolutionTelescope M))
    ((isKProjective_iff M).1 hM) q).1 hq
  exact P.prop_of_iso (asIso q) (resolutionTelescope P hcoprod hregular M)

end ModuleProjectiveGeneration
end DGAlgebra
