import MaoLuKoszulBimodules.ExtUnit
import MaoLuConstantModules.ForgetComparison

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex MaoLuDG MaoLuResolution MaoLuExt DGAlgebra
open MaoLuConstantModules MaoLuInvariants
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def residueRestrictedComponent (ψ : E→ₐ[k]k) (q : ℤ) :
    (restrictedComplex (R := k) (residueComplex ψ)).X q≃ₗ[k](MaoLuExt.trivialComplex k).X q where
  toFun r := r
  invFun r := r
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    apply Subtype.ext
    change (ψ (algebraMap k E r)) • x.val=r • x.val
    rw [ψ.commutes]
    rfl

def residueRestrictedIso (ψ : E→ₐ[k]k) :
    restrictedComplex (R := k) (residueComplex ψ)≅MaoLuExt.trivialComplex k :=
  HomologicalComplex.Hom.isoOfComponents (fun q => (residueRestrictedComponent ψ q).toModuleIso)
    (by intro p q _; apply ModuleCat.hom_ext; apply LinearMap.ext; intro r; rfl)

theorem restricted_quasiIso_iff {K L : CochainComplex (ModuleCat.{0} E) ℤ} (f : K⟶L) :
    QuasiIso (((ModuleCat.restrictScalars (algebraMap k E)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f)↔QuasiIso f := by
  let F := ModuleCat.restrictScalars (algebraMap k E)
  letI : F.ReflectsIsomorphisms := {
    reflects {X Y} g hg := by
      rw [ConcreteCategory.isIso_iff_bijective]
      have hb : Function.Bijective (F.map g) :=
        (ConcreteCategory.isIso_iff_bijective _).mp hg
      exact hb }
  exact quasiIso_map_iff_of_preservesHomology f F

def resolutionExtUnitUnderlyingArrow (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i : Fin n) (hi : i.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (r : k), (φ s).val (scalarVector i r)=ψ s • scalarVector i r) :
    Arrow.mk (((ModuleCat.restrictScalars (algebraMap k E)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (resolutionExtUnit S φ i hi ψ hscalar))≅
        Arrow.mk (unitChain S i hi) :=
  Arrow.isoMk (residueRestrictedIso ψ) (resolutionRestrictedIso S φ) (by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    rfl)

theorem resolutionExtUnit_quasiIso (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i : Fin n) (hi : i.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (r : k), (φ s).val (scalarVector i r)=ψ s • scalarVector i r)
    (hu : QuasiIso (unitChain S i hi)) : QuasiIso (resolutionExtUnit S φ i hi ψ hscalar) := by
  apply (restricted_quasiIso_iff (k := k) _).1
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (resolutionExtUnitUnderlyingArrow S φ i hi ψ hscalar)).2 hu

theorem paperUnitChain1_quasiIso {k : Type} [CommRing k] :
    QuasiIso (unitChain (semiFree1 k) 0 rfl) := by
  letI : QuasiIso (augmentationChain (semiFree1 k) 0 (augF_df1 0)) := dgAugmentation1_quasiIso k
  apply (quasiIso_iff_comp_right (unitChain (semiFree1 k) 0 rfl)
    (augmentationChain (semiFree1 k) 0 (augF_df1 0))).mp
  rw [unit_augmentation]
  infer_instance

theorem paperUnitChain2_quasiIso {k : Type} [CommRing k] :
    QuasiIso (unitChain (semiFree2 k) 0 rfl) := by
  letI : QuasiIso (augmentationChain (semiFree2 k) 0 (augF_df2 0)) := dgAugmentation2_quasiIso k
  apply (quasiIso_iff_comp_right (unitChain (semiFree2 k) 0 rfl)
    (augmentationChain (semiFree2 k) 0 (augF_df2 0))).mp
  rw [unit_augmentation]
  infer_instance

theorem paperExtUnit1_quasiIso {k : Type} [Field k] : QuasiIso (paperExtUnit1 (k := k)) :=
  resolutionExtUnit_quasiIso _ _ _ _ _ _ paperUnitChain1_quasiIso

theorem paperExtUnit2_quasiIso {k : Type} [Field k] : QuasiIso (paperExtUnit2 (k := k)) :=
  resolutionExtUnit_quasiIso _ _ _ _ _ _ paperUnitChain2_quasiIso

end
end MaoLuKoszulBimodules
