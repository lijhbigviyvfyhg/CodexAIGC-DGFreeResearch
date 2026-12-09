import MaoLuKoszulShift.TranslationHomogeneous
import MaoLuKoszulFunctors.HomotopyFunctor
import DGAlgebra.ModuleConeLift

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem homOpPrecompHomogeneous_ofHom (M : Bimod A B) {P P' : LeftModule A}
    (f : P' ⟶ P) :
    homOpPrecompHomogeneous M (strictMapToModuleCocycle f).val =
      (strictMapToModuleCocycle (homOpPrecomp M f)).val := by
  apply Subtype.ext
  exact moduleHomPrecompHomogeneous_ofHom f (leftUnderlying M)

def homConeFirst (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :=
  (strictMapToModuleCocycle (homOpPrecomp M (moduleConeInr f))).val

def homConeSecond (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :=
  -homOpPrecompHomogeneous M (moduleConeInlCochain f)

theorem homConeFirst_closed (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    δ 0 1 (homConeFirst M f).val = 0 := δ_ofHom _

theorem homConeSecond_d (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    δ (-1) 0 (homConeSecond M f).val +
      (homConeFirst M f).val.comp (Cochain.ofHom (homOpPrecomp M f).hom) (add_zero 0) = 0 := by
  have hd := congrArg Subtype.val
    (homOpPrecompHomogeneous_d M (moduleConeInlCochain f))
  change δ (-1) 0 (homOpPrecompHomogeneous M (moduleConeInlCochain f)).val =
    (homOpPrecompHomogeneous M
      (moduleHomDifferential N (moduleCone f) (-1) 0 (moduleConeInlCochain f))).val at hd
  rw [moduleConeInl_δ] at hd
  change δ (-1) 0 (homOpPrecompHomogeneous M (moduleConeInlCochain f)).val =
    (homOpPrecompHomogeneous M (strictMapToModuleCocycle (f ≫ moduleConeInr f)).val).val at hd
  rw [homOpPrecompHomogeneous_ofHom] at hd
  have hc := (homOpContravariant M).map_comp
    (moduleConeInr f).op f.op
  change homOpPrecomp M (f ≫ moduleConeInr f) =
    homOpPrecomp M (moduleConeInr f) ≫ homOpPrecomp M f at hc
  change δ (-1) 0 (-(homOpPrecompHomogeneous M (moduleConeInlCochain f)).val) + _ = 0
  rw [δ_neg,hd]
  change -Cochain.ofHom (homOpPrecomp M (f ≫ moduleConeInr f)).hom + _ = 0
  rw [hc,Mod_.comp_hom',Cochain.ofHom_comp]
  exact neg_add_cancel _

def homConeCochain (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    aLinearCochains (homOpGradedAction M (moduleCone f)).toModule
      (moduleCone (homOpPrecomp M f)) (-1) :=
  moduleConeLiftCochain (homOpPrecomp M f) (homConeFirst M f) (homConeSecond M f) (by omega)

theorem homConeCochain_closed (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    δ (-1) 0 (homConeCochain M f).val = 0 := by
  change δ (-1) 0
    (CochainComplex.mappingCone.liftCochain (homOpPrecomp M f).hom
      (homConeFirst M f).val (homConeSecond M f).val (by omega)) = 0
  rw [CochainComplex.mappingCone.δ_liftCochain _ _ _ _ 1 (by omega),
    homConeFirst_closed,homConeSecond_d]
  simp

end
end MaoLuKoszulShift
