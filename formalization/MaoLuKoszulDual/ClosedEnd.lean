import MaoLuKoszulDual.ConstantProduct
import MaoLuExt.EndCohomology

namespace MaoLuKoszulDual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuExt MaoLuDG MaoLuResolution
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R} {n : ℕ}

def closedEndLinear (S : FiniteSemiFree D n) : zeroEnd S →ₗ[R]
    moduleCycles (vectorModule S) (vectorModule S) 0 :=
  (strictMapLinearEquivModuleCocycle (vectorModule S) (vectorModule S)).toLinearMap.comp
    (zeroToStrict S).toLinearMap

def endInclusionLinear (S : FiniteSemiFree D n) : zeroEnd S →ₗ[R]
    aLinearCochains (vectorModule S) (vectorModule S) 0 :=
  (moduleCycles (vectorModule S) (vectorModule S) 0).subtype.comp (closedEndLinear S)

theorem endInclusionLinear_cochain (S : FiniteSemiFree D n) (f : zeroEnd S) :
    endInclusionLinear S f=zeroEndCochain S f := by
  change (strictMapToModuleCocycle (moduleCocycleToStrictMap
    ⟨zeroEndCochain S f,zeroEndCochain_closed S f⟩)).val=zeroEndCochain S f
  exact congrArg Subtype.val ((strictMapEquivModuleCocycle (vectorModule S) (vectorModule S)).apply_symm_apply
    ⟨zeroEndCochain S f,zeroEndCochain_closed S f⟩)

theorem endInclusionLinear_closed (S : FiniteSemiFree D n) (f : zeroEnd S) :
    moduleHomDifferential (vectorModule S) (vectorModule S) 0 1 (endInclusionLinear S f)=0 :=
  (closedEndLinear S f).property

theorem endInclusionLinear_one (S : FiniteSemiFree D n) :
    endInclusionLinear S 1=endIdentity (vectorModule S) := by
  have h := congrArg (fun f : CategoryTheory.End (vectorModule S) => (strictMapToModuleCocycle f).val)
    (zeroToStrict S).map_one
  exact h

theorem endInclusionLinear_mul (S : FiniteSemiFree D n) (f g : zeroEnd S) :
    moduleCochainComp (endInclusionLinear S g) (endInclusionLinear S f) (by decide)=
      endInclusionLinear S (f*g) := by
  rw [endInclusionLinear_cochain,endInclusionLinear_cochain,endInclusionLinear_cochain]
  exact zeroEndCochain_product S f g

end
end MaoLuKoszulDual
