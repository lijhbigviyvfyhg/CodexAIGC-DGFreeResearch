import DGAlgebra.ModuleConeDesc
import DGAlgebra.ModuleTranslation

universe u
open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

theorem moduleConeProj_translationInv (f : M ⟶ N) :
    moduleCochainComp (strictMapToModuleCocycle (moduleConeProj f)).val
      (moduleTranslationInv M 1) (zero_add 1) = moduleConeFstCochain f := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  subst q
  change ((Cochain.ofHom (moduleConeProj f).hom).comp
    (moduleTranslationInv M 1).val (zero_add 1)).v p (p + 1) rfl = _
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, moduleTranslationInv_v]
  have hv := Cochain.congr_v (coneProjectionUnderlying_cochain f) p p (add_zero p)
  rw [Cochain.ofHom_v, cochain_rightShift_v'] at hv
  change (coneProjectionUnderlying f).f p ≫ 𝟙 _ = (mappingCone.fst f.hom).val.v p (p + 1) rfl
  exact (Category.comp_id _).trans hv

end DGAlgebra
