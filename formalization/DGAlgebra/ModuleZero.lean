import DGAlgebra.ModuleHomotopy

/-! Zero objects of strict DG modules and their A-linear homotopy category. -/

universe u

open CategoryTheory Limits MonoidalCategory
open scoped ZeroObject

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

def zeroModule : LeftModule A where
  X := 0
  mod := {
    smul := 0
    one_smul' := (isZero_zero (Complex.{u, u} R)).eq_of_tgt _ _
    mul_smul' := (isZero_zero (Complex.{u, u} R)).eq_of_tgt _ _ }

theorem zeroModule_isZero : IsZero (zeroModule A) := by
  rw [IsZero.iff_id_eq_zero]
  apply Mod_.hom_ext
  exact (isZero_zero (Complex.{u, u} R)).eq_of_tgt _ _

instance leftModuleHasZeroObject : HasZeroObject (LeftModule A) :=
  ⟨⟨zeroModule A, zeroModule_isZero A⟩⟩

theorem homotopy_zeroModule_isZero : IsZero ((toModuleHomotopy A).obj (zeroModule A)) := by
  rw [IsZero.iff_id_eq_zero]
  rw [← (toModuleHomotopy A).map_id, (zeroModule_isZero A).eq_of_src (𝟙 _) 0,
    Functor.map_zero]

instance moduleHomotopyHasZeroObject : HasZeroObject (ModuleHomotopyCategory A) :=
  ⟨⟨(toModuleHomotopy A).obj (zeroModule A), homotopy_zeroModule_isZero A⟩⟩

end DGAlgebra
