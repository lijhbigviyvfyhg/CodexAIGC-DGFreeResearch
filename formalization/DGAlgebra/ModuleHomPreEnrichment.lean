import DGAlgebra.ModuleHomEnrichment

/-! Signed homogeneous precomposition and homotopy invariance in the first Hom variable. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleHomPrecompHomogeneous {M M' : LeftModule A} {k : ℤ}
    (s : aLinearCochains M' M k) (N : LeftModule A) :
    Cochain (moduleHomComplex M N) (moduleHomComplex M' N) k :=
  Cochain.mk fun p _q hpq => ModuleCat.ofHom
    { toFun := fun z => (k * p).negOnePow • moduleCochainComp s z (by omega)
      map_add' := fun z w => by
        apply Subtype.ext
        change (k * p).negOnePow • s.val.comp (z.val + w.val) (by omega) = _
        rw [Cochain.comp_add, smul_add]
        rfl
      map_smul' := fun r z => by
        apply Subtype.ext
        change (k * p).negOnePow • s.val.comp (r • z.val) (by omega) = _
        rw [Cochain.comp_smul, smul_comm]
        rfl }

theorem moduleHomPrecompHomogeneous_δ {M M' : LeftModule A} {k : ℤ}
    (s : aLinearCochains M' M k) (N : LeftModule A) :
    δ k (k + 1) (moduleHomPrecompHomogeneous s N) =
      moduleHomPrecompHomogeneous (moduleHomDifferential M' M k (k + 1) s) N := by
  ext p q hpq z
  rw [δ_v k (k + 1) rfl _ p q hpq (p + k) (p + 1) (by omega) rfl]
  apply Subtype.ext
  change δ (p + k) q ((k * p).negOnePow • s.val.comp z.val (by omega)) +
      (k + 1).negOnePow • ((k * (p + 1)).negOnePow •
        s.val.comp (δ p (p + 1) z.val) (by omega)) =
    ((k + 1) * p).negOnePow • (δ k (k + 1) s.val).comp z.val (by omega)
  rw [δ_units_smul, δ_comp s.val z.val (by omega) (k + 1) (p + 1) q (by omega) rfl rfl,
    smul_add, smul_smul, smul_smul]
  have h₁ : (k * p).negOnePow * p.negOnePow = ((k + 1) * p).negOnePow := by
    rw [← Int.negOnePow_add]
    congr 1
    ring
  have h₂ : (k + 1).negOnePow * (k * (p + 1)).negOnePow = -(k * p).negOnePow := by
    rw [← Int.negOnePow_add, show k + 1 + k * (p + 1) = k * p + (2 * k + 1) by ring,
      Int.negOnePow_add, Int.negOnePow_two_mul_add_one, mul_neg, mul_one]
  rw [h₁, h₂, Units.neg_smul]
  abel

@[simp]
theorem moduleHomPrecompHomogeneous_ofHom {M M' : LeftModule A} (f : M' ⟶ M)
    (N : LeftModule A) :
    moduleHomPrecompHomogeneous (strictMapToModuleCocycle f).val N =
      Cochain.ofHom (moduleHomPrecomp f N) := by
  apply Cochain.ext₀
  intro p
  ext z
  apply Subtype.ext
  change (0 * p).negOnePow • (Cochain.ofHom f.hom).comp z.val (zero_add p) = _
  simp only [zero_mul, Int.negOnePow_zero, one_smul]
  rfl

theorem moduleHomPrecompHomogeneous_add {M M' : LeftModule A} {k : ℤ}
    (s t : aLinearCochains M' M k) (N : LeftModule A) :
    moduleHomPrecompHomogeneous (s + t) N =
      moduleHomPrecompHomogeneous s N + moduleHomPrecompHomogeneous t N := by
  ext p q hpq z
  apply Subtype.ext
  change (k * p).negOnePow • (s.val + t.val).comp z.val (by omega) = _
  rw [Cochain.add_comp, smul_add]
  rfl

theorem ModuleHomotopic.homPrecomp {M M' : LeftModule A} {f g : M' ⟶ M}
    (h : ModuleHomotopic f g) (N : LeftModule A) :
    Nonempty (Homotopy (moduleHomPrecomp f N) (moduleHomPrecomp g N)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨(Cochain.equivHomotopy _ _).symm ⟨moduleHomPrecompHomogeneous s N, ?_⟩⟩
  have hpre : δ (-1) 0 (moduleHomPrecompHomogeneous s N) =
      moduleHomPrecompHomogeneous (moduleHomDifferential M' M (-1) 0 s) N := by
    simpa using moduleHomPrecompHomogeneous_δ s N
  rw [hpre]
  have hδ : moduleHomDifferential M' M (-1) 0 s =
      (strictMapToModuleCocycle f).val - (strictMapToModuleCocycle g).val :=
    Subtype.ext hs
  rw [hδ]
  have hadd := moduleHomPrecompHomogeneous_add
    ((strictMapToModuleCocycle f).val - (strictMapToModuleCocycle g).val)
    (strictMapToModuleCocycle g).val N
  rw [sub_add_cancel, moduleHomPrecompHomogeneous_ofHom,
    moduleHomPrecompHomogeneous_ofHom] at hadd
  exact hadd

end DGAlgebra
