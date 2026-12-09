import MaoLuKoszulFunctors.HomogeneousPrecomp

namespace MaoLuKoszulFunctors
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem homOpPrecompHomogeneous_d (M : Bimod A B) {P P' : LeftModule A}
    {k : ℤ} (s : aLinearCochains P' P k) :
    moduleHomDifferential (homOpGradedAction M P).toModule
      (homOpGradedAction M P').toModule k (k+1) (homOpPrecompHomogeneous M s) =
    homOpPrecompHomogeneous M (moduleHomDifferential P' P k (k+1) s) := by
  apply Subtype.ext
  exact moduleHomPrecompHomogeneous_δ s (leftUnderlying M)

theorem homOpPrecomp_moduleHomotopic (M : Bimod A B)
    {P P' : LeftModule A} {f g : P' ⟶ P} (h : ModuleHomotopic f g) :
    ModuleHomotopic (homOpPrecomp M f) (homOpPrecomp M g) := by
  obtain ⟨s,hs⟩ := h
  refine ⟨homOpPrecompHomogeneous M s,?_⟩
  change δ (-1) 0 (moduleHomPrecompHomogeneous s (leftUnderlying M)) =
    Cochain.ofHom (moduleHomPrecomp f (leftUnderlying M)) -
      Cochain.ofHom (moduleHomPrecomp g (leftUnderlying M))
  have hpre : δ (-1) 0 (moduleHomPrecompHomogeneous s (leftUnderlying M)) =
      moduleHomPrecompHomogeneous (moduleHomDifferential P' P (-1) 0 s)
        (leftUnderlying M) := by
    simpa using moduleHomPrecompHomogeneous_δ s (leftUnderlying M)
  rw [hpre]
  have hδ : moduleHomDifferential P' P (-1) 0 s =
      (strictMapToModuleCocycle f).val - (strictMapToModuleCocycle g).val :=
    Subtype.ext hs
  rw [hδ]
  have hadd := moduleHomPrecompHomogeneous_add
    ((strictMapToModuleCocycle f).val - (strictMapToModuleCocycle g).val)
    (strictMapToModuleCocycle g).val (leftUnderlying M)
  rw [sub_add_cancel,moduleHomPrecompHomogeneous_ofHom,
    moduleHomPrecompHomogeneous_ofHom] at hadd
  exact (eq_sub_iff_add_eq).2 hadd.symm

end
end MaoLuKoszulFunctors
