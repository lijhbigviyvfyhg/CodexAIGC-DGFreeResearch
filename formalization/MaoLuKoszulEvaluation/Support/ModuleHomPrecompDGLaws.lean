import DGAlgebra.ModuleHomPreEnrichment
import MaoLuKoszulEvaluation.Support.ModuleHomHomogeneousPostcomp

/-! Linear and graded composition laws for signed homogeneous precomposition. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleHomPrecompHomogeneousLinearMap (M M' N : LeftModule A) (n : ℤ) :
    aLinearCochains M M' n →ₗ[R] Cochain (moduleHomComplex M' N) (moduleHomComplex M N) n where
  toFun f := moduleHomPrecompHomogeneous f N
  map_add' f g := moduleHomPrecompHomogeneous_add f g N
  map_smul' r f := by
    apply Cochain.ext
    intro p q hpq
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change (n * p).negOnePow • (r • f.val).comp z.val (by omega) =
      r • ((n * p).negOnePow • f.val.comp z.val (by omega))
    rw [Cochain.smul_comp, smul_comm]

theorem moduleHomPrecompHomogeneous_comp {M M' M'' : LeftModule A} (N : LeftModule A)
    {n m k : ℤ} (f : aLinearCochains M M' n) (g : aLinearCochains M' M'' m) (h : n + m = k) :
    moduleHomPrecompHomogeneous (moduleCochainComp f g h) N =
      (n * m).negOnePow • (moduleHomPrecompHomogeneous g N).comp
        (moduleHomPrecompHomogeneous f N) (by omega) := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.units_smul_v,
    Cochain.comp_v _ _ (show m + n = k by omega) p (p + m) q rfl (by omega)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change (k * p).negOnePow • (f.val.comp g.val h).comp z.val (by omega) =
    (n * m).negOnePow • ((n * (p + m)).negOnePow •
      f.val.comp ((m * p).negOnePow • g.val.comp z.val (by omega)) (by omega))
  rw [Cochain.comp_assoc _ _ _ h (show m + p = p + m by omega) (by omega),
    Cochain.comp_units_smul, smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  have hs : n * m + n * (p + m) + m * p = k * p + 2 * (n * m) := by
    rw [← h]
    ring
  rw [hs, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

theorem moduleHomPrecompHomogeneous_postcomp {M M' N N' : LeftModule A}
    {n m k : ℤ} (f : aLinearCochains M M' n) (g : aLinearCochains N N' m) (h : m + n = k) :
    (moduleHomHomogeneousPostcomp M' g).comp (moduleHomPrecompHomogeneous f N') h =
      (n * m).negOnePow • (moduleHomPrecompHomogeneous f N).comp
        (moduleHomHomogeneousPostcomp M g) (by omega) := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.comp_v _ _ h p (p + m) q rfl (by omega), Cochain.units_smul_v,
    Cochain.comp_v _ _ (show n + m = k by omega) p (p + n) q rfl (by omega)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change (n * (p + m)).negOnePow • f.val.comp (z.val.comp g.val rfl) (by omega) =
    (n * m).negOnePow • (((n * p).negOnePow • f.val.comp z.val (by omega)).comp g.val (by omega))
  rw [Cochain.units_smul_comp,
    Cochain.comp_assoc _ _ _ (show n + p = p + n by omega) rfl (by omega),
    smul_smul, ← Int.negOnePow_add]
  congr 1
  congr 1
  ring

end DGAlgebra
