import MaoLuKoszulShift.TranslationHomogeneous

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem translationInv_strict_naturality {N N' : LeftModule A} (f : N ⟶ N') (n : ℤ) :
    moduleCochainComp (moduleTranslationInv N n) (strictMapToModuleCocycle f).val (add_zero n) =
      moduleCochainComp (strictMapToModuleCocycle ((moduleShiftFunctor (A := A) n).map f)).val
        (moduleTranslationInv N' n) (zero_add n) := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q h
  obtain rfl : q=p+n := h.symm
  change ((moduleTranslationInv N n).val.comp (Cochain.ofHom f.hom) (add_zero n)).v p (p+n) rfl =
    ((Cochain.ofHom ((moduleShiftFunctor (A := A) n).map f).hom).comp
      (moduleTranslationInv N' n).val (zero_add n)).v p (p+n) rfl
  rw [Cochain.comp_v _ _ (add_zero n) p (p+n) (p+n) rfl (add_zero (p+n)),
    Cochain.comp_v _ _ (zero_add n) p p (p+n) (add_zero p) rfl,
    moduleTranslationInv_v,moduleTranslationInv_v]
  simp only [Cochain.ofHom_v,HomologicalComplex.XIsoOfEq_rfl,Iso.refl_hom,
    Category.id_comp,Category.comp_id]
  rw [moduleShiftFunctor_map_hom]
  rfl

end
end MaoLuKoszulShift
