import MaoLuKoszulBimodules.ShiftUnitAction
import MaoLuInvariants.LocalAlgebra

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex MaoLuDG MaoLuResolution MaoLuExt DGAlgebra
open MaoLuConstantModules MaoLuInvariants
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def residueComplex (ψ : E→ₐ[k]k) : CochainComplex (ModuleCat.{0} E) ℤ :=
  ((ModuleCat.restrictScalars ψ.toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (MaoLuExt.trivialComplex k)

/-- The map k→P uses the residue action on k; it is not an A-linear map. -/
def resolutionExtUnit (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i : Fin n) (hi : i.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (r : k), (φ s).val (scalarVector i r)=ψ s • scalarVector i r) :
    residueComplex ψ⟶resolutionOrdinaryComplex S φ where
  f q := by
    letI := resolutionComponentModule S φ q
    exact ModuleCat.ofHom (X := (residueComplex ψ).X q)
      (Y := (resolutionOrdinaryComplex S φ).X q) {
        toFun r := unitLinear i q r
        map_add' r s := (unitLinear i q).map_add r s
        map_smul' s r := by
          apply Subtype.ext
          change scalarVector i (ψ s • r.val)=(φ s).val (scalarVector i r.val)
          exact ((scalarVector i).map_smul (ψ s) r.val).trans (hscalar s r.val).symm }
  comm' p q _ := by
    letI := resolutionComponentModule S φ p
    letI := resolutionComponentModule S φ q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (vectorComplex S).d p q (unitLinear i p r)=
      unitLinear i q ((MaoLuExt.trivialComplex k).d p q r)
    exact congrArg (fun f : (MaoLuExt.trivialComplex k).X p⟶(vectorComplex S).X q => f r)
      ((unitChain S i hi).comm p q)

def paperExtUnit1 {k : Type} [Field k] :
    residueComplex (constant3 (k := k))⟶paperExtComplex1 k :=
  resolutionExtUnit (semiFree1 k) (zeroEndPresentation1 k).toAlgHom 0 rfl constant3
    (polynomialEndMap_scalarVector (semiFree1 k) (shift1 k) shift1_cube rfl (by decide))

def paperExtUnit2 {k : Type} [Field k] :
    residueComplex (constant4 (k := k))⟶paperExtComplex2 k :=
  resolutionExtUnit (semiFree2 k) (zeroEndPresentation2 k).toAlgHom 0 rfl constant4
    (polynomialEndMap_scalarVector (semiFree2 k) (shift2 k) shift2_fourth rfl (by decide))

end
end MaoLuKoszulBimodules
