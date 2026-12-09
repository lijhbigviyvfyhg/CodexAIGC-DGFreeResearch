import MaoLuKoszulFunctors.PaperFunctors
import MaoLuKoszulFunctors.DerivedHomModels
import MaoLuKoszulFunctors.RestrictionIsoModels

namespace MaoLuKoszulFunctors
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open MaoLuDG MaoLuResolution MaoLuExt MaoLuInvariants MaoLuKoszulDual MaoLuKoszulBimodules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def resolutionRightAsLeftIso (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    rightAsLeft (resolutionBimodule S φ) ≅ resolutionExtOpModule S φ :=
  leftRightIso (resolutionExtOpModule S φ)

def resolutionRightUnit (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (ψ : E→ₐ[k]k) (u : residueDGModule ψ ⟶ resolutionExtModule S φ) :
    (restrictScalars (MaoLuRightActions.constantOppositeIso (R := k) (S := E)).hom).obj
        (residueDGModule ψ) ⟶ rightAsLeft (resolutionBimodule S φ) :=
  (restrictScalars (MaoLuRightActions.constantOppositeIso (R := k) (S := E)).hom).map u ≫
    (resolutionRightAsLeftIso S φ).inv

theorem resolutionRightUnit_quasiIso (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (ψ : E→ₐ[k]k) (u : residueDGModule ψ ⟶ resolutionExtModule S φ)
    (hu : IsQuasiIso u) : IsQuasiIso (resolutionRightUnit S φ ψ u) := by
  change QuasiIso (u.hom ≫ 𝟙 _)
  rw [Category.comp_id]
  exact hu

def resolutionRightUnitDerivedIso (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (ψ : E→ₐ[k]k) (u : residueDGModule ψ ⟶ resolutionExtModule S φ)
    (hu : IsQuasiIso u) :
    (toDerived (opposite (constantAlgebra (R := k) E))).obj
        (rightAsLeft (resolutionBimodule S φ)) ≅
      (toDerived (opposite (constantAlgebra (R := k) E))).obj
        ((restrictScalars (MaoLuRightActions.constantOppositeIso (R := k) (S := E)).hom).obj
          (residueDGModule ψ)) := by
  letI := (toDerived_map_isIso_iff _ (resolutionRightUnit S φ ψ u)).2
    (resolutionRightUnit_quasiIso S φ ψ u hu)
  exact (asIso ((toDerived _).map (resolutionRightUnit S φ ψ u))).symm

def constantOppositeRestrictedImage (P : LeftModule (constantAlgebra (R := k) E)) :
    (constantOppositeDerived (k := k) (E := E)).functor.obj
      ((toDerived (opposite (constantAlgebra (R := k) E))).obj
        ((restrictScalars (MaoLuRightActions.constantOppositeIso (R := k) (S := E)).hom).obj P)) ≅
      (toDerived (constantAlgebra (R := k) E)).obj P :=
  (quasiIsoStrictDerivedFactors
    (MaoLuRightActions.constantOppositeIso (R := k) (S := E)).inv (by infer_instance)).app _ ≪≫
      (toDerived (constantAlgebra (R := k) E)).mapIso
        (restrictionRoundTripIso (MaoLuRightActions.constantOppositeIso (R := k) (S := E)).symm P)

/-- The actual regular original A module maps to the actual residue module of
the truncated Ext algebra. The comparison retains the complete Ext action. -/
def koszulHomRegularImage (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (ψ : E→ₐ[k]k) (u : residueDGModule ψ ⟶ resolutionExtModule S φ)
    (hu : IsQuasiIso u) :
    ((derivedHomOpFunctor (resolutionBimodule S φ)) ⋙
      (constantOppositeDerived (k := k) (E := E)).functor).obj
        (Opposite.op ((toDerived (dgAlgebra D)).obj (regularModule (dgAlgebra D)))) ≅
      (toDerived (constantAlgebra (R := k) E)).obj (residueDGModule ψ) :=
  (constantOppositeDerived (k := k) (E := E)).functor.mapIso
    (derivedHomOpOnRegular (resolutionBimodule S φ) ≪≫
      resolutionRightUnitDerivedIso S φ ψ u hu) ≪≫
        constantOppositeRestrictedImage (residueDGModule ψ)

def koszulHomRegularImage1 (k : Type) [Field k] :
    (koszulHomFunctor1 k).obj
        (Opposite.op ((toDerived (dgAlgebra (data1 k))).obj (regularModule (dgAlgebra (data1 k))))) ≅
      (toDerived (constantAlgebra (R := k) (Truncated k 3))).obj (residueDGModule constant3) :=
  koszulHomRegularImage (semiFree1 k) (zeroEndPresentation1 k).toAlgHom constant3
    paperExtUnitDG1 paperExtUnitDG1_quasiIso

def koszulHomRegularImage2 (k : Type) [Field k] :
    (koszulHomFunctor2 k).obj
        (Opposite.op ((toDerived (dgAlgebra (data2 k))).obj (regularModule (dgAlgebra (data2 k))))) ≅
      (toDerived (constantAlgebra (R := k) (Truncated k 4))).obj (residueDGModule constant4) :=
  koszulHomRegularImage (semiFree2 k) (zeroEndPresentation2 k).toAlgHom constant4
    paperExtUnitDG2 paperExtUnitDG2_quasiIso

end
end MaoLuKoszulFunctors
