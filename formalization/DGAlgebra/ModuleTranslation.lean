import DGAlgebra.ModuleShiftHom

/-! The closed homogeneous translation isomorphism and its signed naturality. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R]

theorem cochain_rightShift_v' {K L : Complex.{u, u} R} {m : ℤ}
    (f : Cochain K L m) (n m' : ℤ) (hm : m' + n = m)
    (p q : ℤ) (hpq : p + m' = q) :
    (f.rightShift n m' hm).v p q hpq = f.v p (q + n) (by omega) := by
  rw [Cochain.rightShift_v _ n m' hm p q hpq (q + n) (by omega)]
  simp

theorem cochain_comp_rightShift {K L P : Complex.{u, u} R} {l m k : ℤ}
    (f : Cochain K L l) (g : Cochain L P m) (h : l + m = k)
    (n m' k' : ℤ) (hm : m' + n = m) (hk : k' + n = k) :
    (f.comp g h).rightShift n k' hk =
      f.comp (g.rightShift n m' hm) (by omega) := by
  apply Cochain.ext
  intro p q hpq
  rw [cochain_rightShift_v',
    Cochain.comp_v f g h p (p + l) (q + n) rfl (by omega),
    Cochain.comp_v _ _ (show l + m' = k' by omega) p (p + l) q rfl (by omega),
    cochain_rightShift_v']

theorem cochain_rightShift_comp_shift {K L P : Complex.{u, u} R} {l m k : ℤ}
    (f : Cochain K L l) (g : Cochain L P m) (h : l + m = k)
    (n l' k' : ℤ) (hl : l' + n = l) (hk : k' + n = k) :
    (f.rightShift n l' hl).comp (g.shift n) (by omega) =
      (f.comp g h).rightShift n k' hk := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.comp_v _ _ (show l' + m = k' by omega) p (p + l') q rfl (by omega),
    cochain_rightShift_v', Cochain.shift_v', cochain_rightShift_v',
    Cochain.comp_v f g h p (p + l' + n) (q + n) (by omega) (by omega)]

variable {A : Algebra R}

theorem isALinear_rightShift_iff {M N : LeftModule A} {m : ℤ}
    (f : Cochain M.X N.X m) (n m' : ℤ) (hm : m' + n = m) :
    IsALinear (M := M) (N := shiftModule N n) (f.rightShift n m' hm) ↔ IsALinear f := by
  have hsign (i : ℤ) : (m' * i).negOnePow * (i * n).negOnePow = (m * i).negOnePow := by
    rw [← Int.negOnePow_add, mul_comm i n, ← add_mul, hm]
  constructor
  · intro hf i t hit a
    apply (Cochain.rightShiftAddEquiv M.X N.X t n (t - n) (by omega)).injective
    change ((actionCochain M i a).comp f hit).rightShift n (t - n) (by omega) =
      ((m * i).negOnePow • f.comp (actionCochain N i a) (by omega)).rightShift
        n (t - n) (by omega)
    have h := hf i (t - n) (by omega) a
    rw [shiftModule_actionCochain, Cochain.comp_units_smul, smul_smul, hsign] at h
    rw [cochain_comp_rightShift _ _ hit n m' (t - n) hm (by omega),
      Cochain.rightShift_units_smul,
      ← cochain_rightShift_comp_shift _ _ (show m + i = t by omega)
        n m' (t - n) hm (by omega)]
    exact h
  · intro hf i t hit a
    rw [shiftModule_actionCochain, Cochain.comp_units_smul, smul_smul, hsign,
      cochain_rightShift_comp_shift _ _ (show m + i = t + n by omega)
        n m' t hm rfl,
      ← Cochain.rightShift_units_smul,
      ← cochain_comp_rightShift _ _ (show i + m = t + n by omega) n m' t hm rfl,
      hf i (t + n) (by omega) a]

def moduleTranslation (M : LeftModule A) (n : ℤ) :
    aLinearCochains M (shiftModule M n) (-n) :=
  ⟨(Cochain.ofHom (𝟙 M.X)).rightShift n (-n) (by omega),
    (isALinear_rightShift_iff _ n (-n) (by omega)).2 (isALinear_strictMap (𝟙 M))⟩

def moduleTranslationInv (M : LeftModule A) (n : ℤ) :
    aLinearCochains (shiftModule M n) M n :=
  ⟨(Cochain.ofHom (𝟙 (M.X⟦n⟧))).rightUnshift n (zero_add n), by
    apply (isALinear_rightShift_iff _ n 0 (zero_add n)).1
    rw [Cochain.rightShift_rightUnshift]
    exact isALinear_strictMap (𝟙 (shiftModule M n))⟩

theorem moduleTranslation_closed (M : LeftModule A) (n : ℤ) :
    moduleHomDifferential M (shiftModule M n) (-n) (-n + 1) (moduleTranslation M n) = 0 := by
  apply Subtype.ext
  change δ (-n) (-n + 1) ((Cochain.ofHom (𝟙 M.X)).rightShift n (-n) (by omega)) = 0
  rw [Cochain.δ_rightShift _ n (-n) (-n + 1) (by omega) 1 (by omega),
    δ_ofHom, Cochain.rightShift_zero, smul_zero]

theorem moduleTranslationInv_closed (M : LeftModule A) (n : ℤ) :
    moduleHomDifferential (shiftModule M n) M n (n + 1) (moduleTranslationInv M n) = 0 := by
  apply Subtype.ext
  change δ n (n + 1) ((Cochain.ofHom (𝟙 (M.X⟦n⟧))).rightUnshift n (zero_add n)) = 0
  rw [Cochain.δ_rightUnshift _ n (zero_add n) (n + 1) 1 (by omega),
    δ_ofHom, Cochain.rightUnshift_zero, smul_zero]

theorem moduleTranslation_v (M : LeftModule A) (n p q : ℤ) (hpq : p + -n = q) :
    (moduleTranslation M n).val.v p q hpq =
      (M.X.XIsoOfEq (show p = q + n by omega)).hom := by
  change ((Cochain.ofHom (𝟙 M.X)).rightShift n (-n) (by omega)).v p q hpq = _
  obtain rfl : p = q + n := by omega
  rw [cochain_rightShift_v', Cochain.ofHom_v]
  simp

theorem moduleTranslationInv_v (M : LeftModule A) (n p q : ℤ) (hpq : p + n = q) :
    (moduleTranslationInv M n).val.v p q hpq = (M.X.XIsoOfEq hpq).hom := by
  change ((Cochain.ofHom (𝟙 (M.X⟦n⟧))).rightUnshift n (zero_add n)).v p q hpq = _
  rw [Cochain.rightUnshift_v _ n (zero_add n) p q hpq p (add_zero p),
    Cochain.ofHom_v, HomologicalComplex.id_f, Category.id_comp]
  rfl

theorem moduleTranslation_comp_inv (M : LeftModule A) (n : ℤ) :
    moduleCochainComp (moduleTranslation M n) (moduleTranslationInv M n) (neg_add_cancel n) =
      (⟨Cochain.ofHom (𝟙 M.X), isALinear_strictMap (𝟙 M)⟩ : aLinearCochains M M 0) := by
  apply Subtype.ext
  apply Cochain.ext₀
  intro p
  change ((moduleTranslation M n).val.comp (moduleTranslationInv M n).val
    (neg_add_cancel n)).v p p (add_zero p) = _
  rw [Cochain.comp_v _ _ (neg_add_cancel n) p (p - n) p (by omega) (by omega),
    moduleTranslation_v, moduleTranslationInv_v]
  simp [HomologicalComplex.XIsoOfEq]

theorem moduleTranslationInv_comp (M : LeftModule A) (n : ℤ) :
    moduleCochainComp (moduleTranslationInv M n) (moduleTranslation M n) (add_neg_cancel n) =
      (⟨Cochain.ofHom (𝟙 (shiftModule M n).X), isALinear_strictMap (𝟙 (shiftModule M n))⟩ :
        aLinearCochains (shiftModule M n) (shiftModule M n) 0) := by
  apply Subtype.ext
  apply Cochain.ext₀
  intro p
  change ((moduleTranslationInv M n).val.comp (moduleTranslation M n).val
    (add_neg_cancel n)).v p p (add_zero p) = _
  rw [Cochain.comp_v _ _ (add_neg_cancel n) p (p + n) p rfl (by omega),
    moduleTranslationInv_v, moduleTranslation_v]
  simp [HomologicalComplex.XIsoOfEq]
  rfl

theorem moduleTranslation_naturality {M N : LeftModule A} {m : ℤ}
    (f : aLinearCochains M N m) (n : ℤ) :
    moduleCochainComp (moduleTranslation M n) (moduleShiftCochain f n)
        (show -n + m = m - n by omega) =
      (m * n).negOnePow • moduleCochainComp f (moduleTranslation N n)
        (show m + -n = m - n by omega) := by
  apply Subtype.ext
  change (moduleTranslation M n).val.comp ((m * n).negOnePow • f.val.shift n) (by omega) =
    (m * n).negOnePow • f.val.comp (moduleTranslation N n).val (by omega)
  rw [Cochain.comp_units_smul]
  congr 1
  change ((Cochain.ofHom (𝟙 M.X)).rightShift n (-n) (by omega)).comp (f.val.shift n) (by omega) =
    f.val.comp ((Cochain.ofHom (𝟙 N.X)).rightShift n (-n) (by omega)) (by omega)
  rw [cochain_rightShift_comp_shift _ f.val (zero_add m) n (-n) (m - n)
      (by omega) (by omega),
    ← cochain_comp_rightShift f.val _ (add_zero m) n (-n) (m - n) (by omega) (by omega)]
  simp

end DGAlgebra
