import MaoLuRightActions.OrdinaryBimoduleMaps
import MaoLuRightActions.TruncatedActions

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def OrdinaryActionData.truncLEInclusion {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (p : ℤ) : (D.truncLE p).bimodule⟶D.bimodule :=
  ordinaryBimoduleMap _ _ (K.ιTruncLE p) (fun s => CochainComplex.ιTruncLE_naturality (D.action s) p)

def OrdinaryActionData.truncGEProjection {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (p : ℤ) : D.bimodule⟶(D.truncGE p).bimodule :=
  ordinaryBimoduleMap _ _ (K.πTruncGE p) (fun s => (CochainComplex.πTruncGE_naturality (D.action s) p).symm)

theorem concentrated_isLE (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ)
    (hK : ∀ q : ℤ, q≠p → IsZero (K.homology q)) : K.IsLE p := by
  rw [CochainComplex.isLE_iff]
  intro q hq
  exact (HomologicalComplex.exactAt_iff_isZero_homology K q).mpr (hK q (by omega))

theorem concentrated_isGE (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ)
    (hK : ∀ q : ℤ, q≠p → IsZero (K.homology q)) : K.IsGE p := by
  rw [CochainComplex.isGE_iff]
  intro q hq
  exact (HomologicalComplex.exactAt_iff_isZero_homology K q).mpr (hK q (by omega))

theorem concentrated_truncLE_quasiIso (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ)
    (hK : ∀ q : ℤ, q≠p → IsZero (K.homology q)) : QuasiIso (K.ιTruncLE p) :=
  (CochainComplex.quasiIso_ιTruncLE_iff K p).mpr (concentrated_isLE K p hK)

theorem concentrated_truncLE_isGE (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ)
    (hK : ∀ q : ℤ, q≠p → IsZero (K.homology q)) : (K.truncLE p).IsGE p := by
  letI : QuasiIso (K.ιTruncLE p) := concentrated_truncLE_quasiIso K p hK
  rw [CochainComplex.isGE_iff]
  intro q hq
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (asIso (homologyMap (K.ιTruncLE p) q)).isZero_iff.mpr (hK q (by omega))

theorem concentrated_truncGE_truncLE_quasiIso (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ)
    (hK : ∀ q : ℤ, q≠p → IsZero (K.homology q)) : QuasiIso ((K.truncLE p).πTruncGE p) :=
  (CochainComplex.quasiIso_πTruncGE_iff (K.truncLE p) p).mpr (concentrated_truncLE_isGE K p hK)

theorem OrdinaryActionData.concentrated_truncLEInclusion_quasiIso {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (p : ℤ)
    (hK : ∀ q : ℤ, q≠p → IsZero (K.homology q)) : QuasiIso (D.truncLEInclusion p).hom :=
  ordinaryBimoduleMap_quasiIso _ _ _ _ (concentrated_truncLE_quasiIso K p hK)

theorem OrdinaryActionData.concentrated_truncGEProjection_quasiIso {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (p : ℤ)
    (hK : ∀ q : ℤ, q≠p → IsZero (K.homology q)) : QuasiIso ((D.truncLE p).truncGEProjection p).hom :=
  ordinaryBimoduleMap_quasiIso _ _ _ _ (concentrated_truncGE_truncLE_quasiIso K p hK)

/-- A canonical zigzag of actual bimodule quasi-isomorphisms from an arbitrary
one-degree-cohomology bimodule to a complex supported in that degree. -/
def OrdinaryActionData.concentratedDerivedIso {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (p : ℤ)
    (hK : ∀ q : ℤ, q≠p → IsZero (K.homology q)) :
    (toDerivedBimodule _ _).obj D.bimodule≅(toDerivedBimodule _ _).obj ((D.truncLE p).truncGE p).bimodule := by
  let A := constantAlgebra (R := R) S
  let Q := toDerivedBimodule A A
  letI : IsIso (Q.map (D.truncLEInclusion p)) := (toDerivedBimodule_map_isIso_iff A A _).mpr
    (D.concentrated_truncLEInclusion_quasiIso p hK)
  letI : IsIso (Q.map ((D.truncLE p).truncGEProjection p)) := (toDerivedBimodule_map_isIso_iff A A _).mpr
    (D.concentrated_truncGEProjection_quasiIso p hK)
  exact (asIso (Q.map (D.truncLEInclusion p))).symm≪≫asIso (Q.map ((D.truncLE p).truncGEProjection p))

end
end MaoLuRightActions
