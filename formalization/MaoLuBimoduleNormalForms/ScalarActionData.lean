import MaoLuBimoduleNormalForms.OrdinaryActionIsomorphisms
import Mathlib.CategoryTheory.Linear.Basic

namespace MaoLuBimoduleNormalForms
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod MaoLuRightActions
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def scalarActionData (K : CochainComplex (ModuleCat.{0} S) ℤ) (φ : S→ₐ[R]S) :
    OrdinaryActionData (R := R) K where
  action := (algebraMap S (End K)).comp φ.toRingHom
  base r := by
    change algebraMap S (End K) (φ (algebraMap R S r))=_
    rw [φ.commutes,Algebra.algebraMap_eq_smul_one]
    rfl

theorem scalarActionData_action (K : CochainComplex (ModuleCat.{0} S) ℤ) (φ : S→ₐ[R]S) (s : S) :
    (scalarActionData K φ).action s=φ s • 𝟙 K :=
  Algebra.algebraMap_eq_smul_one (φ s)

/-- An actual one-degree bimodule with regular left action and the specified
possibly noninvertible algebra endomorphism as right action. -/
def twistedStalk (p : ℤ) (φ : S→ₐ[R]S) : Bimod (constantAlgebra (R := R) S) (constantAlgebra S) :=
  (scalarActionData ((single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S)) φ).bimodule

end
end MaoLuBimoduleNormalForms
