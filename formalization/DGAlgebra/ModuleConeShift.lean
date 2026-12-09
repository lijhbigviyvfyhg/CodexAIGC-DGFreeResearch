import DGAlgebra.ModuleConeRotate
import DGAlgebra.ModuleShiftForget

/-! Shifts preserve standard DG-module triangles, with the book's signs. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
open CategoryTheory.Pretriangulated

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

set_option maxHeartbeats 1200000 in
def moduleConeShiftIso (f : M ⟶ N) (n : ℤ) :
    shiftModule (moduleCone f) n ≅ moduleCone (moduleShiftStrictMap A f n) := by
  letI : Mod_Class A.X ((mappingCone f.hom)⟦n⟧) := (shiftModule (moduleCone f) n).mod
  letI : Mod_Class A.X (mappingCone (f.hom⟦n⟧')) :=
    (moduleCone (moduleShiftStrictMap A f n)).mod
  let e : (shiftModule (moduleCone f) n).X ≅
      (moduleCone (moduleShiftStrictMap A f n)).X := mappingCone.shiftIso f.hom n
  let α : aLinearCochains (shiftModule (moduleCone f) n) (shiftModule M n) 1 :=
    n.negOnePow • ⟨(moduleConeFstCochain f).val.shift n,
      isALinear_cochain_shift (M := moduleCone f) (N := M) (moduleConeFstCochain f).property n⟩
  let β : aLinearCochains (shiftModule (moduleCone f) n) (shiftModule N n) 0 :=
    ⟨(moduleConeSndCochain f).val.shift n,
      isALinear_cochain_shift (M := moduleCone f) (N := N) (moduleConeSndCochain f).property n⟩
  letI : IsMod_Hom A.X e.hom :=
    (isALinear_ofHom_iff (M := shiftModule (moduleCone f) n)
      (N := moduleCone (moduleShiftStrictMap A f n)) e.hom).1 (by
      dsimp only [e, mappingCone.shiftIso]
      rw [mappingCone.ofHom_lift]
      exact (moduleConeLiftCochain (P := shiftModule (moduleCone f) n)
        (moduleShiftStrictMap A f n) α β (zero_add 1)).property)
  exact InternalModule.isoOfUnderlyingIso e

@[simp]
theorem moduleConeShiftIso_hom_hom (f : M ⟶ N) (n : ℤ) :
    (moduleConeShiftIso f n).hom.hom = (mappingCone.shiftIso f.hom n).hom := rfl

@[simp]
theorem moduleConeShiftIso_inv_hom (f : M ⟶ N) (n : ℤ) :
    (moduleConeShiftIso f n).inv.hom = (mappingCone.shiftIso f.hom n).inv := rfl

end DGAlgebra

