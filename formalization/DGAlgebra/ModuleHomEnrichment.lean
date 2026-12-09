import DGAlgebra.ModuleHomFunctor

/-! Homogeneous postcomposition on the A-linear Hom complexes, with its differential. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleHomPostcompHomogeneous (M : LeftModule A) {N N' : LeftModule A} {k : ℤ}
    (s : aLinearCochains N N' k) :
    Cochain (moduleHomComplex M N) (moduleHomComplex M N') k :=
  Cochain.mk fun _p _q hpq => ModuleCat.ofHom
    { toFun := fun z => moduleCochainComp z s hpq
      map_add' := fun z w => Subtype.ext (Cochain.add_comp z.val w.val s.val hpq)
      map_smul' := fun r z => Subtype.ext (Cochain.smul_comp r z.val s.val hpq) }

theorem moduleHomPostcompHomogeneous_δ (M : LeftModule A) {N N' : LeftModule A} {k : ℤ}
    (s : aLinearCochains N N' k) :
    δ k (k + 1) (moduleHomPostcompHomogeneous M s) =
      moduleHomPostcompHomogeneous M (moduleHomDifferential N N' k (k + 1) s) := by
  ext p q hpq z
  rw [δ_v k (k + 1) rfl _ p q hpq (p + k) (p + 1) (by omega) rfl]
  apply Subtype.ext
  change δ (p + k) q (z.val.comp s.val rfl) +
      (k + 1).negOnePow • ((δ p (p + 1) z.val).comp s.val (by omega)) =
    z.val.comp (δ k (k + 1) s.val) hpq
  rw [δ_comp z.val s.val rfl (p + 1) (k + 1) q (by omega) rfl rfl]
  simp only [Int.negOnePow_succ, Units.neg_smul]
  abel

@[simp]
theorem moduleHomPostcompHomogeneous_ofHom (M : LeftModule A) {N N' : LeftModule A}
    (f : N ⟶ N') :
    moduleHomPostcompHomogeneous M (strictMapToModuleCocycle f).val =
      Cochain.ofHom (moduleHomPostcomp M f) := by
  apply Cochain.ext₀
  intro p
  rfl

theorem moduleHomPostcompHomogeneous_add (M : LeftModule A) {N N' : LeftModule A} {k : ℤ}
    (s t : aLinearCochains N N' k) :
    moduleHomPostcompHomogeneous M (s + t) =
      moduleHomPostcompHomogeneous M s + moduleHomPostcompHomogeneous M t := by
  ext p q hpq z
  apply Subtype.ext
  exact Cochain.comp_add z.val s.val t.val hpq

theorem ModuleHomotopic.homPostcomp {N N' : LeftModule A} {f g : N ⟶ N'}
    (h : ModuleHomotopic f g) (M : LeftModule A) :
    Nonempty (Homotopy (moduleHomPostcomp M f) (moduleHomPostcomp M g)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨(Cochain.equivHomotopy _ _).symm ⟨moduleHomPostcompHomogeneous M s, ?_⟩⟩
  have hpost : δ (-1) 0 (moduleHomPostcompHomogeneous M s) =
      moduleHomPostcompHomogeneous M (moduleHomDifferential N N' (-1) 0 s) := by
    simpa using moduleHomPostcompHomogeneous_δ M s
  rw [hpost]
  have hδ : moduleHomDifferential N N' (-1) 0 s =
      (strictMapToModuleCocycle f).val - (strictMapToModuleCocycle g).val :=
    Subtype.ext hs
  rw [hδ]
  have hadd := moduleHomPostcompHomogeneous_add M
    ((strictMapToModuleCocycle f).val - (strictMapToModuleCocycle g).val)
    (strictMapToModuleCocycle g).val
  rw [sub_add_cancel, moduleHomPostcompHomogeneous_ofHom,
    moduleHomPostcompHomogeneous_ofHom] at hadd
  exact hadd

end DGAlgebra
