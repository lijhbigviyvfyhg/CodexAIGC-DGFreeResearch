import DGAlgebra.ModuleHomFunctor

/-! Postcomposition by arbitrary homogeneous A-linear cochains, including its DG laws. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleHomHomogeneousPostcomp (P : LeftModule A) {M N : LeftModule A} {n : ℤ}
    (f : aLinearCochains M N n) : Cochain (moduleHomComplex P M) (moduleHomComplex P N) n :=
  Cochain.mk fun _p _q hpq => ModuleCat.ofHom {
    toFun := fun z => moduleCochainComp z f hpq
    map_add' := fun z w => Subtype.ext (Cochain.add_comp z.val w.val f.val hpq)
    map_smul' := fun r z => Subtype.ext (Cochain.smul_comp r z.val f.val hpq) }

def moduleHomHomogeneousPostcompLinearMap (P M N : LeftModule A) (n : ℤ) :
    aLinearCochains M N n →ₗ[R] Cochain (moduleHomComplex P M) (moduleHomComplex P N) n where
  toFun := moduleHomHomogeneousPostcomp P
  map_add' f g := by
    apply Cochain.ext
    intro p q hpq
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact Cochain.comp_add z.val f.val g.val hpq
  map_smul' r f := by
    apply Cochain.ext
    intro p q hpq
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact Cochain.comp_smul z.val r f.val hpq

theorem moduleHomHomogeneousPostcomp_comp (P : LeftModule A)
    {M N T : LeftModule A} {n m k : ℤ}
    (f : aLinearCochains M N n) (g : aLinearCochains N T m) (h : n + m = k) :
    moduleHomHomogeneousPostcomp P (moduleCochainComp f g h) =
      (moduleHomHomogeneousPostcomp P f).comp (moduleHomHomogeneousPostcomp P g) h := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.comp_v _ _ h p (p + n) q rfl (by omega)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (moduleCochainComp_assoc z f g rfl h (by omega)).symm

theorem moduleHomHomogeneousPostcomp_differential (P : LeftModule A)
    {M N : LeftModule A} {n : ℤ} (f : aLinearCochains M N n) :
    δ n (n + 1) (moduleHomHomogeneousPostcomp P f) =
      moduleHomHomogeneousPostcomp P (moduleHomDifferential M N n (n + 1) f) := by
  apply Cochain.ext
  intro p q hpq
  obtain rfl : q = p + n + 1 := by omega
  rw [δ_v n (n + 1) rfl _ p (p + n + 1) (by omega) (p + n) (p + 1) (by omega) rfl]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change moduleHomDifferential P N (p + n) (p + n + 1) (moduleCochainComp z f rfl) +
    (n + 1).negOnePow • moduleCochainComp (moduleHomDifferential P M p (p + 1) z) f (by omega) =
      moduleCochainComp z (moduleHomDifferential M N n (n + 1) f) (by omega)
  rw [moduleCochainComp_δ, Int.negOnePow_succ, Units.neg_smul]
  abel

theorem moduleHomHomogeneousPostcomp_ofHom (P : LeftModule A)
    {M N : LeftModule A} (f : M ⟶ N) :
    moduleHomHomogeneousPostcomp P (strictMapToModuleCocycle f).val =
      Cochain.ofHom (moduleHomPostcomp P f) := by
  apply Cochain.ext₀
  intro p
  rw [Cochain.ofHom_v]
  rfl

end DGAlgebra
