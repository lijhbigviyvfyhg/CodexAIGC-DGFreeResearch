import MaoLuKoszulBimodules.ExtUnitComparison
import MaoLuKoszulBimodules.ResolutionExtModule
import MaoLuKoszulBimodules.ConstantModuleMaps

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuDG MaoLuResolution MaoLuExt MaoLuInvariants MaoLuBimod
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def residueDGModule (ψ : E→ₐ[k]k) : LeftModule (constantAlgebra (R := k) E) :=
  InternalModule.transport (fromOrdinaryObject (R := k) (residueComplex ψ)) (residueRestrictedIso ψ)

theorem residueDG_scalar (ψ : E→ₐ[k]k) (q : ℤ) (s : E) (v : trivialPiece k q) :
    scalarLinear (residueDGModule ψ) q s v=ψ s • v := by
  change (actionMap (residueDGModule ψ)).f q
    (tmul (constantAlgebra (R := k) E).X (MaoLuExt.trivialComplex k)
      0 q q (zero_add q) (scalarElement s) v)=ψ s • v
  erw [transported_action_element]
  change (actionMap (fromOrdinaryObject (R := k) (residueComplex ψ))).f q
    (tmul (constantAlgebra (R := k) E).X (restrictedComplex (R := k) (residueComplex ψ))
      0 q q (zero_add q) (scalarElement s) v)=ψ s • v
  exact MaoLuRightActions.ordinary_left_element (R := k) (residueComplex ψ) q s v

def resolutionExtUnitDG (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i : Fin n) (hi : i.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (r : k), (φ s).val (scalarVector i r)=ψ s • scalarVector i r) :
    residueDGModule ψ⟶resolutionExtModule S φ := by
  letI : Mod_Class (constantAlgebra (R := k) E).X (MaoLuExt.trivialComplex k) :=
    (residueDGModule ψ).mod
  letI : Mod_Class (constantAlgebra (R := k) E).X (vectorComplex S) :=
    (resolutionExtModule S φ).mod
  letI : IsMod_Hom (constantAlgebra (R := k) E).X (unitChain S i hi) := by
    apply constantModuleMap_of_elements (M := residueDGModule ψ) (N := resolutionExtModule S φ)
    intro q s v
    rw [residueDG_scalar]
    change unitLinear i q (ψ s • v)=
      (actionMap (resolutionExtModule S φ)).f q
        (tmul (constantAlgebra (R := k) E).X (vectorComplex S) 0 q q (zero_add q)
          (scalarElement s) (unitLinear i q v))
    rw [resolutionExt_left_element]
    apply Subtype.ext
    change scalarVector i (ψ s • v.val)=(φ s).val (scalarVector i v.val)
    exact ((scalarVector i).map_smul (ψ s) v.val).trans (hscalar s v.val).symm
  exact ⟨unitChain S i hi⟩

def paperExtUnitDG1 {k : Type} [Field k] :
    residueDGModule (constant3 (k := k))⟶
      resolutionExtModule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom :=
  resolutionExtUnitDG (semiFree1 k) (zeroEndPresentation1 k).toAlgHom 0 rfl constant3
    (polynomialEndMap_scalarVector (semiFree1 k) (shift1 k) shift1_cube rfl (by decide))

def paperExtUnitDG2 {k : Type} [Field k] :
    residueDGModule (constant4 (k := k))⟶
      resolutionExtModule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom :=
  resolutionExtUnitDG (semiFree2 k) (zeroEndPresentation2 k).toAlgHom 0 rfl constant4
    (polynomialEndMap_scalarVector (semiFree2 k) (shift2 k) shift2_fourth rfl (by decide))

theorem paperExtUnitDG1_quasiIso {k : Type} [Field k] : IsQuasiIso (paperExtUnitDG1 (k := k)) := by
  change QuasiIso (unitChain (semiFree1 k) 0 rfl)
  exact paperUnitChain1_quasiIso

theorem paperExtUnitDG2_quasiIso {k : Type} [Field k] : IsQuasiIso (paperExtUnitDG2 (k := k)) := by
  change QuasiIso (unitChain (semiFree2 k) 0 rfl)
  exact paperUnitChain2_quasiIso

end
end MaoLuKoszulBimodules
