import MaoLuDual.HomRightFunctor
import DGAlgebra.ModuleHomPreEnrichment
import DGAlgebra.ModuleCochainComponents

namespace MaoLuKoszulFunctors
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem moduleCochainComp_units_smul_left {L M N : LeftModule A}
    {i j q : ℤ} (e : ℤˣ) (f : aLinearCochains L M i)
    (g : aLinearCochains M N j) (h : i+j=q) :
    moduleCochainComp (e • f) g h = e • moduleCochainComp f g h := by
  apply Subtype.ext
  exact Cochain.units_smul_comp e f.val g.val h

theorem moduleCochainComp_units_smul_right {L M N : LeftModule A}
    {i j q : ℤ} (f : aLinearCochains L M i) (e : ℤˣ)
    (g : aLinearCochains M N j) (h : i+j=q) :
    moduleCochainComp f (e • g) h = e • moduleCochainComp f g h := by
  apply Subtype.ext
  exact Cochain.comp_units_smul f.val e g.val h

/-- The sign in homogeneous precomposition is exactly the sign required for
linearity over the full opposite DG algebra. -/
theorem homOpPrecompHomogeneous_linear (M : Bimod A B) {P P' : LeftModule A}
    {k : ℤ} (s : aLinearCochains P' P k) :
    IsALinear (A := opposite B)
      (M := (homOpGradedAction M P).toModule)
      (N := (homOpGradedAction M P').toModule)
      (moduleHomPrecompHomogeneous s (leftUnderlying M)) := by
  apply (isALinear_iff_components _).2
  intro i j q h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b z
  simp only [GradedAction.actionComponent_toModule]
  change (k*(i+j)).negOnePow •
      moduleCochainComp s (moduleCochainComp z (rightModuleOperator M i b) (by omega)) (by omega) =
    (k*i).negOnePow • moduleCochainComp
      ((k*j).negOnePow • moduleCochainComp s z (by omega))
      (rightModuleOperator M i b) (by omega)
  have ha := moduleCochainComp_assoc (nm := j+k) (ml := i+j) (nml := q)
    s z (rightModuleOperator M i b) (by omega) (by omega) (by omega)
  rw [moduleCochainComp_units_smul_left,smul_smul,ha,← Int.negOnePow_add]
  congr 1
  ring

def homOpPrecompHomogeneous (M : Bimod A B) {P P' : LeftModule A}
    {k : ℤ} (s : aLinearCochains P' P k) :
    aLinearCochains (homOpGradedAction M P).toModule
      (homOpGradedAction M P').toModule k :=
  ⟨moduleHomPrecompHomogeneous s (leftUnderlying M),homOpPrecompHomogeneous_linear M s⟩

end
end MaoLuKoszulFunctors
