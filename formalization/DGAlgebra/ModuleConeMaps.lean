import DGAlgebra.ModuleCone
import DGAlgebra.ModuleTranslation

/-! The strict inclusion and projection of a DG mapping cone. -/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

theorem shiftModule_actionComponent (M : LeftModule A) (n i j q : ℤ) (h : i + j = q) :
    actionComponent (shiftModule M n) i j q h =
      (i * n).negOnePow • actionComponent M i (j + n) (q + n) (by omega) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a m
  have hc := Cochain.congr_v (shiftModule_actionCochain M n i a) j q (by omega)
  have he := congrArg (fun f : (shiftModule M n).X.X j ⟶ (shiftModule M n).X.X q => f m) hc
  simpa [actionCochain, homogeneousAction, Cochain.shift_v', TensorProduct.curry_apply] using he

@[simp]
theorem moduleCone_actionComponent (f : M ⟶ N) (i j q : ℤ) (h : i + j = q) :
    actionComponent (moduleCone f) i j q h = coneActionComponent f i j q h :=
  GradedAction.actionComponent_toModule _ i j q h

@[reassoc]
theorem coneActionComponent_inr (f : M ⟶ N) (i j q : ℤ) (h : i + j = q) :
    (A.X.X i ◁ homotopyCofiber.inrX f.hom j) ≫ coneActionComponent f i j q h =
      actionComponent N i j q h ≫ homotopyCofiber.inrX f.hom q := by
  simp [coneActionComponent, Preadditive.comp_add, Linear.comp_units_smul,
    ← whiskerLeft_comp_assoc]

def moduleConeInr (f : M ⟶ N) : N ⟶ moduleCone f := by
  letI : Mod_Class A.X N.X := N.mod
  letI : Mod_Class A.X (mappingCone f.hom) := (moduleCone f).mod
  have hmod : IsMod_Hom A.X (mappingCone.inr f.hom) :=
    (isModHom_iff_actionComponent (M := N) (N := moduleCone f) (mappingCone.inr f.hom)).2 (by
      intro i j q h
      change actionComponent N i j q h ≫ homotopyCofiber.inrX f.hom q =
        (A.X.X i ◁ homotopyCofiber.inrX f.hom j) ≫ actionComponent (moduleCone f) i j q h
      rw [moduleCone_actionComponent]
      exact (coneActionComponent_inr f i j q h).symm)
  exact Mod_.Hom.mk' (mappingCone.inr f.hom) hmod.smul_hom

def coneProjectionUnderlying (f : M ⟶ N) : mappingCone f.hom ⟶ M.X⟦(1 : ℤ)⟧ where
  f p := homotopyCofiber.fstX f.hom p (p + 1) rfl
  comm' p q h := by
    change p + 1 = q at h
    subst q
    change homotopyCofiber.fstX f.hom p (p + 1) rfl ≫
      ((1 : ℤ).negOnePow • M.X.d (p + 1) (p + 1 + 1)) =
        (mappingCone f.hom).d p (p + 1) ≫
          homotopyCofiber.fstX f.hom (p + 1) (p + 1 + 1) rfl
    rw [cone_d_fst f p (p + 1) rfl]
    simp

def moduleConeProj (f : M ⟶ N) : moduleCone f ⟶ shiftModule M 1 := by
  letI : Mod_Class A.X (mappingCone f.hom) := (moduleCone f).mod
  letI : Mod_Class A.X (M.X⟦(1 : ℤ)⟧) := (shiftModule M 1).mod
  have hmod : IsMod_Hom A.X (coneProjectionUnderlying f) :=
    (isModHom_iff_actionComponent (M := moduleCone f) (N := shiftModule M 1)
      (coneProjectionUnderlying f)).2 (by
      intro i j q h
      rw [moduleCone_actionComponent, shiftModule_actionComponent]
      change coneActionComponent f i j q h ≫ homotopyCofiber.fstX f.hom q (q + 1) rfl =
        (A.X.X i ◁ homotopyCofiber.fstX f.hom j (j + 1) rfl) ≫
          ((i * 1).negOnePow • actionComponent M i (j + 1) (q + 1) (by omega))
      rw [coneActionComponent_fst, mul_one, Linear.comp_units_smul])
  exact Mod_.Hom.mk' (coneProjectionUnderlying f) hmod.smul_hom

@[simp]
theorem moduleConeInr_comp_proj (f : M ⟶ N) : moduleConeInr f ≫ moduleConeProj f = 0 := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext p
  change homotopyCofiber.inrX f.hom p ≫ homotopyCofiber.fstX f.hom p (p + 1) rfl = 0
  exact homotopyCofiber.inrX_fstX f.hom p (p + 1) rfl

end DGAlgebra
