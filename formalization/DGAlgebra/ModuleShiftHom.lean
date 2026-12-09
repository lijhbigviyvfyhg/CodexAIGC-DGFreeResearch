import DGAlgebra.ModuleShiftStructure

/-! The DG action of shifts on the actual A-linear Hom complexes. -/

universe u

open CategoryTheory
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

theorem isALinear_cochain_shift {M N : LeftModule A} {m : ℤ}
    {f : Cochain M.X N.X m} (hf : IsALinear f) (n : ℤ) :
    IsALinear (M := shiftModule M n) (N := shiftModule N n) (f.shift n) := by
  intro i t hit a
  rw [shiftModule_actionCochain, shiftModule_actionCochain,
    Cochain.units_smul_comp, Cochain.comp_units_smul,
    ← cochain_shift_comp, ← cochain_shift_comp, hf i t hit a,
    Cochain.shift_units_smul]
  exact smul_comm _ _ _

/-- Formula 4.1.6: on degree-m cochains the shift by n includes (-1)^(m*n). -/
def moduleShiftCochain {M N : LeftModule A} {m : ℤ}
    (f : aLinearCochains M N m) (n : ℤ) :
    aLinearCochains (shiftModule M n) (shiftModule N n) m :=
  (m * n).negOnePow • ⟨f.val.shift n, isALinear_cochain_shift f.property n⟩

theorem moduleShiftCochain_δ {M N : LeftModule A} {m : ℤ}
    (f : aLinearCochains M N m) (n : ℤ) :
    moduleHomDifferential _ _ m (m + 1) (moduleShiftCochain f n) =
      moduleShiftCochain (moduleHomDifferential M N m (m + 1) f) n := by
  apply Subtype.ext
  change δ m (m + 1) ((m * n).negOnePow • f.val.shift n) =
    ((m + 1) * n).negOnePow • (δ m (m + 1) f.val).shift n
  rw [δ_units_smul, Cochain.δ_shift, smul_smul]
  have hsign : (m * n).negOnePow * n.negOnePow = ((m + 1) * n).negOnePow := by
    rw [add_mul, one_mul, Int.negOnePow_add]
  rw [hsign]

def moduleShiftCochainLinearMap (M N : LeftModule A) (m n : ℤ) :
    aLinearCochains M N m →ₗ[R] aLinearCochains (shiftModule M n) (shiftModule N n) m where
  toFun f := moduleShiftCochain f n
  map_add' f g := by
    apply Subtype.ext
    change (m * n).negOnePow • (f.val + g.val).shift n = _
    rw [Cochain.shift_add, smul_add]
    rfl
  map_smul' r f := by
    apply Subtype.ext
    change (m * n).negOnePow • (r • f.val).shift n =
      r • ((m * n).negOnePow • f.val.shift n)
    rw [Cochain.shift_smul, smul_comm]

/-- The Hom-complex morphism making shift a DG functor (Theorem 4.1.8). -/
def moduleShiftHom (M N : LeftModule A) (n : ℤ) :
    moduleHomComplex M N ⟶ moduleHomComplex (shiftModule M n) (shiftModule N n) where
  f m := ModuleCat.ofHom (moduleShiftCochainLinearMap M N m n)
  comm' m k h := by
    change m + 1 = k at h
    subst k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact moduleShiftCochain_δ f n

theorem moduleShiftCochain_comp {M N P : LeftModule A} {m l k : ℤ}
    (f : aLinearCochains M N m) (g : aLinearCochains N P l) (h : m + l = k) (n : ℤ) :
    moduleShiftCochain (moduleCochainComp f g h) n =
      moduleCochainComp (moduleShiftCochain f n) (moduleShiftCochain g n) h := by
  apply Subtype.ext
  change (k * n).negOnePow • (f.val.comp g.val h).shift n =
    ((m * n).negOnePow • f.val.shift n).comp ((l * n).negOnePow • g.val.shift n) h
  rw [cochain_shift_comp, Cochain.units_smul_comp, Cochain.comp_units_smul, smul_smul]
  have hsign : (m * n).negOnePow * (l * n).negOnePow = (k * n).negOnePow := by
    rw [← Int.negOnePow_add, ← add_mul, h]
  rw [hsign]

theorem moduleShiftCochain_strictMap {M N : LeftModule A} (f : M ⟶ N) (n : ℤ) :
    (moduleShiftCochain
      (⟨Cochain.ofHom f.hom, isALinear_strictMap f⟩ : aLinearCochains M N 0) n).val =
      Cochain.ofHom ((moduleShiftFunctor (A := A) n).map f).hom := by
  change (0 * n).negOnePow • (Cochain.ofHom f.hom).shift n = _
  simp only [zero_mul, Int.negOnePow_zero, one_smul, cochain_shift_ofHom,
    moduleShiftFunctor_map_hom]

end DGAlgebra
