import MaoLuKoszulShift.ShiftIso
import MaoLuKoszulShift.TranslationNaturality
import MaoLuKoszulFunctors.HomotopyFunctor

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem homShiftMap_naturality (M : Bimod A B) {N N' : LeftModule A}
    (f : N ⟶ N') (n : ℤ) :
    homOpPrecomp M f ≫ homShiftMap M N n =
      homShiftMap M N' n ≫ (moduleShiftFunctor (A := opposite B) n).map
        (homOpPrecomp M ((moduleShiftFunctor (A := A) n).map f)) := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (homShiftMap M N n).hom.f q ((moduleHomPrecomp f (leftUnderlying M)).f q z) =
    ((moduleShiftFunctor (A := opposite B) n).map
      (homOpPrecomp M ((moduleShiftFunctor (A := A) n).map f))).hom.f q
        ((homShiftMap M N' n).hom.f q z)
  rw [homShiftMap_component,homShiftMap_component,moduleShiftFunctor_map_hom]
  change (n*q).negOnePow • moduleCochainComp (moduleTranslationInv N n)
      (moduleCochainComp (strictMapToModuleCocycle f).val z (zero_add q)) (add_comm n q) =
    moduleCochainComp (strictMapToModuleCocycle ((moduleShiftFunctor (A := A) n).map f)).val
      ((n*q).negOnePow • moduleCochainComp (moduleTranslationInv N' n) z (add_comm n q)) (zero_add (q+n))
  rw [moduleCochainComp_units_smul_right]
  congr 1
  have h₁ := moduleCochainComp_assoc (nm := n) (ml := q) (nml := q+n)
    (moduleTranslationInv N n) (strictMapToModuleCocycle f).val z (by omega) (by omega) (by omega)
  have h₂ := moduleCochainComp_assoc (nm := n) (ml := q+n) (nml := q+n)
    (strictMapToModuleCocycle ((moduleShiftFunctor (A := A) n).map f)).val
      (moduleTranslationInv N' n) z (by omega) (by omega) (by omega)
  rw [← h₁,translationInv_strict_naturality,h₂]

def shiftedHomFunctor (M : Bimod A B) (n : ℤ) : (LeftModule A)ᵒᵖ ⥤ LeftModule (opposite B) :=
  (moduleShiftFunctor (A := A) n).op ⋙ homOpContravariant M ⋙
    moduleShiftFunctor (A := opposite B) n

set_option maxHeartbeats 1200000 in
def homShiftNatIso (M : Bimod A B) (n : ℤ) : homOpContravariant M ≅ shiftedHomFunctor M n :=
  NatIso.ofComponents (fun N => homShiftIso M N.unop n) (by
    intro N N' f
    exact homShiftMap_naturality M f.unop n)

end
end MaoLuKoszulShift
