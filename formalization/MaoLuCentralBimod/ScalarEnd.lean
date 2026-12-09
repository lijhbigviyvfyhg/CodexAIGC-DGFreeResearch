import MaoLuCentralBimod.ScalarActions

namespace MaoLuCentralBimod
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuBimod MaoLuConstantModules MaoLuTwistFaithful
open CochainComplex.HomComplex
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def scalarEnd (M : LeftModule (constantAlgebra (R := R) S)) (s : S) : M ⟶ M :=
  moduleMapOfOrdinary (s • 𝟙 (ordinaryComplex M))

theorem scalarEnd_component (M : LeftModule (constantAlgebra (R := R) S))
    (s : S) (q : ℤ) (m : M.X.X q) :
    (scalarEnd M s).hom.f q m=scalarLinear M q s m := rfl

theorem scalarEnd_cochain (M : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    Cochain.ofHom (scalarEnd M s).hom=actionCochain M 0 (scalarElement s) := by
  apply Cochain.ext₀
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  exact scalarEnd_component M s q m

def centralScalarEnd (M : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    centralBimodule M ⟶ centralBimodule M := centralFunctor.map (scalarEnd M s)

theorem centralScalarEnd_leftElement (M : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    (centralScalarEnd M s).hom=
      (leftElementAction _ _ (constantElement (R := R) s)).app (centralBimodule M) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change (scalarEnd M s).hom.f q m=
    ((λ_ M.X).inv ≫
      constantElement s ▷ M.X ≫ (centralBimodule M).actLeft).f q m
  rw [central_left_action]
  exact (scalarEnd_component M s q m).trans (leftElementAction_component M q s m).symm

theorem scalarEnd_shift (M : LeftModule (constantAlgebra (R := R) S)) (s : S) (n : ℤ) :
    scalarEnd (shiftModule M n) s=(moduleShiftFunctor n).map (scalarEnd M s) := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext q
  have hs := shiftModule_actionCochain M n 0 (scalarElement (R := R) s)
  simp only [zero_mul,Int.negOnePow_zero,one_smul] at hs
  rw [←scalarEnd_cochain,←scalarEnd_cochain] at hs
  have hv := Cochain.congr_v hs q q (add_zero q)
  rw [Cochain.shift_v'] at hv
  simpa only [Cochain.ofHom_v,moduleShiftFunctor_map_hom] using hv

end
end MaoLuCentralBimod
