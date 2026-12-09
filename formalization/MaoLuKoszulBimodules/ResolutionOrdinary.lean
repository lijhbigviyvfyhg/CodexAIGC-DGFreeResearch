import MaoLuKoszulBimodules.DegreeEndActions
import MaoLuConstantModules.FromOrdinary

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex MaoLuDG MaoLuResolution MaoLuExt DGAlgebra
open MaoLuConstantModules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def resolutionOrdinaryComplex (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    CochainComplex (ModuleCat E) ℤ where
  X q := by
    letI := resolutionComponentModule S φ q
    exact ModuleCat.of E (zVectorPiece k n q)
  d p q := by
    letI := resolutionComponentModule S φ p
    letI := resolutionComponentModule S φ q
    exact ModuleCat.ofHom {
      toFun := (vectorComplex S).d p q
      map_add' := ((vectorComplex S).d p q).hom.map_add
      map_smul' := resolutionScalar_chain S φ p q }
  shape p q h := by
    letI := resolutionComponentModule S φ p
    letI := resolutionComponentModule S φ q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change (vectorComplex S).d p q v=0
    rw [(vectorComplex S).shape p q h]
    rfl
  d_comp_d' p q r _ _ := by
    letI := resolutionComponentModule S φ p
    letI := resolutionComponentModule S φ q
    letI := resolutionComponentModule S φ r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change ((vectorComplex S).d p q ≫ (vectorComplex S).d q r) v=0
    rw [(vectorComplex S).d_comp_d]
    rfl

theorem resolutionScalar_base (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (q : ℤ) (r : k) (v : zVectorPiece k n q) :
    resolutionScalar S φ q (algebraMap k E r) v=r • v := by
  change ((zeroEndDegree S q).comp φ) (algebraMap k E r) v=r • v
  rw [AlgHom.commutes]
  rfl

def resolutionRestrictedComponent (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) (q : ℤ) :
    (restrictedComplex (R := k) (resolutionOrdinaryComplex S φ)).X q≃ₗ[k]zVectorPiece k n q where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r v := resolutionScalar_base S φ q r v

def resolutionRestrictedIso (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    restrictedComplex (R := k) (resolutionOrdinaryComplex S φ)≅vectorComplex S :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (resolutionRestrictedComponent S φ q).toModuleIso) (by
      intro p q _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      rfl)

def resolutionConstantModule (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    LeftModule (MaoLuKoszulDual.constantAlgebra (R := k) E) :=
  fromOrdinaryObject (R := k) (resolutionOrdinaryComplex S φ)

def paperExtComplex1 (k : Type) [CommRing k] [Nontrivial k] :
    CochainComplex (ModuleCat (Truncated k 3)) ℤ :=
  resolutionOrdinaryComplex (semiFree1 k) (zeroEndPresentation1 k).toAlgHom

def paperExtComplex2 (k : Type) [CommRing k] [Nontrivial k] :
    CochainComplex (ModuleCat (Truncated k 4)) ℤ :=
  resolutionOrdinaryComplex (semiFree2 k) (zeroEndPresentation2 k).toAlgHom

end
end MaoLuKoszulBimodules
