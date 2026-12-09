import DGAlgebra.ModuleConeMaps
import DGAlgebra.ModuleCochainComponents

/-! A-linear cone cochains and the null homotopies of consecutive maps. -/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

@[reassoc]
theorem coneActionComponent_inl (f : M ⟶ N) (i j q j' q' : ℤ)
    (h : i + j = q) (hj : j + 1 = j') (hq : q + 1 = q') :
    (A.X.X i ◁ homotopyCofiber.inlX f.hom j' j hj) ≫ coneActionComponent f i j q h =
      i.negOnePow • (actionComponent M i j' q' (by omega) ≫
        homotopyCofiber.inlX f.hom q' q hq) := by
  subst j'
  subst q'
  simp [coneActionComponent, Preadditive.comp_add, Linear.comp_units_smul,
    ← whiskerLeft_comp_assoc]

def moduleConeInlCochain (f : M ⟶ N) : aLinearCochains M (moduleCone f) (-1) :=
  ⟨mappingCone.inl f.hom, by
    apply (isALinear_iff_components (M := M) (N := moduleCone f) _).2
    intro i j q h
    rw [moduleCone_actionComponent]
    change actionComponent M i j (i + j) rfl ≫ homotopyCofiber.inlX f.hom (i + j) q
        (by change q + 1 = i + j; omega) =
      ((-1 : ℤ) * i).negOnePow • ((A.X.X i ◁ homotopyCofiber.inlX f.hom j (j + -1)
        (by change j + -1 + 1 = j; omega)) ≫ coneActionComponent f i (j + -1) q (by omega))
    rw [coneActionComponent_inl f i (j + -1) q j (i + j) (by omega) (by omega) (by omega),
      smul_smul]
    simp⟩

def moduleConeSndCochain (f : M ⟶ N) : aLinearCochains (moduleCone f) N 0 :=
  ⟨mappingCone.snd f.hom, by
    intro i t hit a
    obtain rfl : i = t := by omega
    simp only [zero_mul, Int.negOnePow_zero, one_smul]
    apply Cochain.ext
    intro j q hjq
    rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have he := congrArg
      (fun g : A.X.X i ⊗ (moduleCone f).X.X j ⟶ N.X.X q => g (a ⊗ₜ[R] x))
      (coneActionComponent_snd f i j q (by omega))
    simpa [mappingCone.snd, actionCochain, homogeneousAction, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, moduleCone_actionComponent] using he⟩

theorem moduleConeInl_δ (f : M ⟶ N) :
    moduleHomDifferential M (moduleCone f) (-1) 0 (moduleConeInlCochain f) =
      (⟨Cochain.ofHom (f ≫ moduleConeInr f).hom, isALinear_strictMap (f ≫ moduleConeInr f)⟩ :
        aLinearCochains M (moduleCone f) 0) := by
  apply Subtype.ext
  change δ (-1) 0 (mappingCone.inl f.hom) = _
  rw [mappingCone.δ_inl]
  rfl

theorem moduleCone_comp_inr_nullHomotopic (f : M ⟶ N) :
    ModuleHomotopic (f ≫ moduleConeInr f) 0 := by
  refine ⟨moduleConeInlCochain f, ?_⟩
  change δ (-1) 0 (mappingCone.inl f.hom) = _
  rw [mappingCone.δ_inl]
  simp only [leftModule_zero_hom, Cochain.ofHom_zero, sub_zero]
  rfl

theorem coneProjectionUnderlying_cochain (f : M ⟶ N) :
    Cochain.ofHom (coneProjectionUnderlying f) =
      (mappingCone.fst f.hom).val.rightShift 1 0 (zero_add 1) := by
  apply Cochain.ext₀
  intro p
  rw [cochain_rightShift_v']
  rfl

def moduleConeProjHomotopy (f : M ⟶ N) :
    aLinearCochains (moduleCone f) (shiftModule N 1) (-1) :=
  ⟨(moduleConeSndCochain f).val.rightShift 1 (-1) (by omega),
    (isALinear_rightShift_iff _ 1 (-1) (by omega)).2 (moduleConeSndCochain f).property⟩

theorem coneSnd_rightShift_δ (f : M ⟶ N) :
    δ (-1) 0 ((mappingCone.snd f.hom).rightShift 1 (-1) (by omega)) =
      Cochain.ofHom (coneProjectionUnderlying f ≫
        (CategoryTheory.shiftFunctor (Complex.{u, u} R) (1 : ℤ)).map f.hom) := by
  rw [Cochain.δ_rightShift _ 1 (-1) 0 (by omega) 1 (by omega),
    mappingCone.δ_snd, Cochain.rightShift_neg]
  simp only [Int.negOnePow_one, Units.neg_smul, one_smul, neg_neg]
  rw [Cochain.ofHom_comp, coneProjectionUnderlying_cochain, ← cochain_shift_ofHom,
    cochain_rightShift_comp_shift _ _ (add_zero 1) 1 0 0 (zero_add 1) (zero_add 1)]

theorem moduleCone_proj_shift_nullHomotopic (f : M ⟶ N) :
    ModuleHomotopic (moduleConeProj f ≫ (moduleShiftFunctor (A := A) 1).map f) 0 := by
  refine ⟨moduleConeProjHomotopy f, ?_⟩
  change δ (-1) 0 ((mappingCone.snd f.hom).rightShift 1 (-1) (by omega)) = _
  rw [coneSnd_rightShift_δ]
  simp only [leftModule_zero_hom, Cochain.ofHom_zero, sub_zero,
    Mod_.comp_hom', moduleShiftFunctor_map_hom]
  rfl

end DGAlgebra
