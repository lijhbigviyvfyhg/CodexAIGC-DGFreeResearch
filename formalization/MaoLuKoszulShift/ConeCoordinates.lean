import MaoLuKoszulShift.ConeMap
import MaoLuDGSupport.ModuleConeCochainDecomposition

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem homConeMap_fst (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N')
    (q : ℤ) (z : aLinearCochains (moduleCone f) (leftUnderlying M) q) :
    (CochainComplex.mappingCone.fst (homOpPrecomp M f).hom).val.v (q+ -1) q (by omega)
        ((homConeMap M f).hom.f q z) =
      moduleCochainComp (strictMapToModuleCocycle (moduleConeInr f)).val z (zero_add q) := by
  rw [homConeMap_component]
  have he := congrArg Subtype.val
    (moduleConeLiftCochain_fst (homOpPrecomp M f) (homConeFirst M f) (homConeSecond M f) (by omega))
  change (homConeCochain M f).val.comp
    (CochainComplex.mappingCone.fst (homOpPrecomp M f).hom).val (by omega) =
      (homConeFirst M f).val at he
  have hv := Cochain.congr_v he q q (add_zero q)
  rw [Cochain.comp_v _ _ (by omega) q (q+ -1) q rfl (by omega)] at hv
  exact congrArg (fun g => g z) hv

theorem homConeMap_snd (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N')
    (q : ℤ) (z : aLinearCochains (moduleCone f) (leftUnderlying M) q) :
    (CochainComplex.mappingCone.snd (homOpPrecomp M f).hom).v (q+ -1) (q+ -1) (add_zero _)
        ((homConeMap M f).hom.f q z) =
      (q+1).negOnePow • moduleCochainComp (moduleConeInlCochain f) z (by omega) := by
  rw [homConeMap_component]
  have he := congrArg Subtype.val
    (moduleConeLiftCochain_snd (homOpPrecomp M f) (homConeFirst M f) (homConeSecond M f) (by omega))
  change (homConeCochain M f).val.comp
    (CochainComplex.mappingCone.snd (homOpPrecomp M f).hom) (add_zero (-1)) =
      (homConeSecond M f).val at he
  have hv := Cochain.congr_v he q (q+ -1) rfl
  rw [Cochain.comp_v _ _ (add_zero (-1)) q (q+ -1) (q+ -1) rfl (add_zero _)] at hv
  have hz := congrArg (fun g => g z) hv
  change _ = -((-1*q).negOnePow • moduleCochainComp (moduleConeInlCochain f) z (by omega)) at hz
  exact hz.trans (by rw [neg_one_mul,Int.negOnePow_neg,Int.negOnePow_succ,Units.neg_smul])

end
end MaoLuKoszulShift
