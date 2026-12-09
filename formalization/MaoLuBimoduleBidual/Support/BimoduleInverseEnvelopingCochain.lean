import MaoLuBimoduleBidual.Support.BimoduleEnveloping
import DGAlgebra.ModuleHomFunctor

/-! The explicit inverse enveloping equivalence on all homogeneous cochains. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A C : Algebra R}

def bimoduleInverseCochainLinearMap (M N : LeftModule (envelopingAlgebra A C)) (n : ℤ) :
    aLinearCochains M N n →ₗ[R]
      aLinearCochains
        (InternalBimodule.envelopingModule ((bimoduleEnvelopingEquivalence A C).inverse.obj M))
        (InternalBimodule.envelopingModule ((bimoduleEnvelopingEquivalence A C).inverse.obj N)) n :=
  (moduleHomPostcompCochain _ ((bimoduleEnvelopingEquivalence A C).counitIso.inv.app N) n).comp
    (moduleHomPrecompCochain ((bimoduleEnvelopingEquivalence A C).counitIso.hom.app M) N n)

abbrev bimoduleInverseCochain {M N : LeftModule (envelopingAlgebra A C)} {n : ℤ}
    (f : aLinearCochains M N n) := bimoduleInverseCochainLinearMap M N n f

theorem bimoduleInverseCochain_val {M N : LeftModule (envelopingAlgebra A C)} {n : ℤ}
    (f : aLinearCochains M N n) : (bimoduleInverseCochain f).val = f.val := by
  change ((Cochain.ofHom (𝟙 M.X)).comp f.val (zero_add n)).comp
    (Cochain.ofHom (𝟙 N.X)) (add_zero n) = f.val
  rw [Cochain.id_comp, Cochain.comp_id]

theorem bimoduleInverseCochain_comp {M N T : LeftModule (envelopingAlgebra A C)} {n m k : ℤ}
    (f : aLinearCochains M N n) (g : aLinearCochains N T m) (h : n + m = k) :
    bimoduleInverseCochain (moduleCochainComp f g h) =
      moduleCochainComp (bimoduleInverseCochain f) (bimoduleInverseCochain g) h := by
  apply Subtype.ext
  calc
    _ = f.val.comp g.val h := bimoduleInverseCochain_val _
    _ = (bimoduleInverseCochain f).val.comp (bimoduleInverseCochain g).val h := by
      rw [bimoduleInverseCochain_val, bimoduleInverseCochain_val]

theorem bimoduleInverseCochain_differential {M N : LeftModule (envelopingAlgebra A C)} {n : ℤ}
    (f : aLinearCochains M N n) :
    moduleHomDifferential _ _ n (n + 1) (bimoduleInverseCochain f) =
      bimoduleInverseCochain (moduleHomDifferential M N n (n + 1) f) := by
  apply Subtype.ext
  calc
    _ = δ n (n + 1) f.val := congrArg (δ n (n + 1)) (bimoduleInverseCochain_val f)
    _ = (bimoduleInverseCochain (moduleHomDifferential M N n (n + 1) f)).val :=
      (bimoduleInverseCochain_val (moduleHomDifferential M N n (n + 1) f)).symm

theorem bimoduleInverseCochain_ofHom {M N : LeftModule (envelopingAlgebra A C)} (f : M ⟶ N) :
    bimoduleInverseCochain (strictMapToModuleCocycle f).val =
      (strictMapToModuleCocycle ((InternalBimodule.toEnvelopingModule A C).map
        ((bimoduleEnvelopingEquivalence A C).inverse.map f))).val := by
  apply Subtype.ext
  exact (bimoduleInverseCochain_val _).trans rfl

end DGAlgebra
