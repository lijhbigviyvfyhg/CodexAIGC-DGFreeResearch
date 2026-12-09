import MaoLuKoszulBimodules.ResolutionOrdinary
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Injective

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex MaoLuDG MaoLuResolution MaoLuExt DGAlgebra
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def vectorCoordinate (i : Fin n) (q : ℤ) : zVectorPiece k n q→ₗ[k]zAlgPiece k q where
  toFun v := ⟨v.val i,v.property i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrictedResolutionCoordinate (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i : Fin n) (q : ℤ) :
    (ModuleCat.restrictScalars (algebraMap k E)).obj ((resolutionOrdinaryComplex S φ).X q)⟶
      ModuleCat.of k (zAlgPiece k q) :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars (algebraMap k E)).obj
      ((resolutionOrdinaryComplex S φ).X q)) (Y := ModuleCat.of k (zAlgPiece k q)) {
    toFun v := vectorCoordinate i q v
    map_add' _ _ := rfl
    map_smul' r v := by
      change vectorCoordinate i q (resolutionScalar S φ q (algebraMap k E r) v)=_
      rw [resolutionScalar_base]
      rfl }

/-- The genuine coinduction adjunction, evaluated on the zeroth cell coordinate. -/
def resolutionCoinduced (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i : Fin n) (q : ℤ) :
    (resolutionOrdinaryComplex S φ).X q⟶
      (ModuleCat.coextendScalars (algebraMap k E)).obj (ModuleCat.of k (zAlgPiece k q)) :=
  ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction (algebraMap k E)
    (restrictedResolutionCoordinate S φ i q)

theorem resolutionCoinduced_apply (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i : Fin n) (q : ℤ) (v : (resolutionOrdinaryComplex S φ).X q) (e : E) :
    (resolutionCoinduced S φ i q v e).val=(φ e).val v.val i := rfl

end
end MaoLuKoszulBimodules
