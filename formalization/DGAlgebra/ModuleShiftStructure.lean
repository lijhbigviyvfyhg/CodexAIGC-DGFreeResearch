import DGAlgebra.TensorShiftCochain
import DGAlgebra.ModuleTransport

/-! Cohomological shifts of DG modules with the book's signed action. -/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

/-- The shifted module has exactly the usual shifted underlying complex. -/
def shiftModule (M : LeftModule A) (n : ℤ) : LeftModule A :=
  InternalModule.transport ((tensorShiftFunctor A n).obj M) (tensorShiftUnderlyingIso A M n)

def shiftModuleIso (M : LeftModule A) (n : ℤ) :
    (tensorShiftFunctor A n).obj M ≅ shiftModule M n :=
  InternalModule.transportIso _ (tensorShiftUnderlyingIso A M n)

def moduleShiftFunctor (n : ℤ) : LeftModule A ⥤ LeftModule A where
  obj M := shiftModule M n
  map {M N} f := (shiftModuleIso M n).inv ≫ (tensorShiftFunctor A n).map f ≫
    (shiftModuleIso N n).hom
  map_id M := by simp
  map_comp f g := by simp

theorem moduleShiftFunctor_map_hom {M N : LeftModule A} (f : M ⟶ N) (n : ℤ) :
    ((moduleShiftFunctor (A := A) n).map f).hom =
      (CategoryTheory.shiftFunctor (Complex.{u, u} R) n).map f.hom := by
  change (tensorShiftUnderlyingIso A M n).inv ≫
    (((tensorShiftFunctor A n).map f).hom ≫ (tensorShiftUnderlyingIso A N n).hom) = _
  rw [tensorShiftUnderlyingIso_naturality, Iso.inv_hom_id_assoc]

def moduleShiftForgetIso (n : ℤ) :
    moduleShiftFunctor (A := A) n ⋙ forgetModule A ≅
      forgetModule A ⋙ CategoryTheory.shiftFunctor (Complex.{u, u} R) n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro M N f
    simpa using moduleShiftFunctor_map_hom f n)

/-- Formula 4.1.4: a degree-i algebra element acts on M[n] with the sign (-1)^(i*n). -/
theorem shiftModule_actionCochain (M : LeftModule A) (n i : ℤ) (a : A.X.X i) :
    actionCochain (shiftModule M n) i a =
      (i * n).negOnePow • (actionCochain M i a).shift n := by
  have hi := (isALinear_strictMap (shiftModuleIso M n).hom) i i (add_zero i) a
  simp only [zero_mul, Int.negOnePow_zero, one_smul] at hi
  dsimp only [tensorShiftFunctor, InternalModule.rightTensorFunctor] at hi
  rw [rightTensor_actionCochain] at hi
  have hn := tensorShiftUnderlyingIso_cochain_naturality (actionCochain M i a) n
  have h := hi.symm.trans hn
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.units_smul_v]
  have hv := Cochain.congr_v h p q hpq
  simp only [Cochain.zero_cochain_comp_v, Cochain.units_smul_v, Cochain.ofHom_v] at hv
  rw [← Linear.comp_units_smul] at hv
  apply (cancel_epi ((HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) p).map
    (tensorShiftUnderlyingIso A M n).hom)).1
  exact hv

def moduleShiftZeroIso (M : LeftModule A) : shiftModule M 0 ≅ M := by
  let e : (shiftModule M 0).X ≅ M.X :=
    (shiftFunctorZero (Complex.{u, u} R) ℤ).app M.X
  letI : IsMod_Hom A.X e.hom :=
    (isALinear_ofHom_iff (M := shiftModule M 0) (N := M) e.hom).1 (by
      intro i t hit a
      obtain rfl : i = t := by omega
      simp only [zero_mul, Int.negOnePow_zero, one_smul]
      rw [shiftModule_actionCochain]
      simp only [mul_zero, Int.negOnePow_zero, one_smul]
      exact cochain_shiftZero_hom_naturality (actionCochain M i a))
  exact InternalModule.isoOfUnderlyingIso e

def moduleShiftAddIso (M : LeftModule A) (a b : ℤ) :
    shiftModule M (a + b) ≅ shiftModule (shiftModule M a) b := by
  let e : (shiftModule M (a + b)).X ≅ (shiftModule (shiftModule M a) b).X :=
    (shiftFunctorAdd (Complex.{u, u} R) a b).app M.X
  letI : IsMod_Hom A.X e.hom :=
    (isALinear_ofHom_iff (M := shiftModule M (a + b))
      (N := shiftModule (shiftModule M a) b) e.hom).1 (by
      intro i t hit x
      obtain rfl : i = t := by omega
      simp only [zero_mul, Int.negOnePow_zero, one_smul]
      rw [shiftModule_actionCochain, shiftModule_actionCochain,
        shiftModule_actionCochain, Cochain.shift_units_smul,
        Cochain.units_smul_comp, Cochain.comp_units_smul,
        Cochain.comp_units_smul, smul_smul]
      dsimp only [e]
      erw [cochain_shiftAdd_hom_naturality]
      have hsign : (i * (a + b)).negOnePow = (i * b).negOnePow * (i * a).negOnePow := by
        rw [mul_add, Int.negOnePow_add, mul_comm]
      rw [hsign]
      rfl)
  exact InternalModule.isoOfUnderlyingIso e

@[simp] theorem moduleShiftZeroIso_hom_hom (M : LeftModule A) :
    (moduleShiftZeroIso M).hom.hom =
      (shiftFunctorZero (Complex.{u, u} R) ℤ).hom.app M.X := rfl

@[simp] theorem moduleShiftZeroIso_inv_hom (M : LeftModule A) :
    (moduleShiftZeroIso M).inv.hom =
      (shiftFunctorZero (Complex.{u, u} R) ℤ).inv.app M.X := rfl

@[simp] theorem moduleShiftAddIso_hom_hom (M : LeftModule A) (a b : ℤ) :
    (moduleShiftAddIso M a b).hom.hom =
      (shiftFunctorAdd (Complex.{u, u} R) a b).hom.app M.X := rfl

@[simp] theorem moduleShiftAddIso_inv_hom (M : LeftModule A) (a b : ℤ) :
    (moduleShiftAddIso M a b).inv.hom =
      (shiftFunctorAdd (Complex.{u, u} R) a b).inv.app M.X := rfl

def moduleShiftZero : moduleShiftFunctor (A := A) 0 ≅ 𝟭 (LeftModule A) :=
  NatIso.ofComponents (fun M => moduleShiftZeroIso M) (by
    intro M N f
    apply Mod_.hom_ext
    simpa only [Mod_.comp_hom', moduleShiftFunctor_map_hom,
      moduleShiftZeroIso_hom_hom, Functor.id_map] using
      (shiftFunctorZero (Complex.{u, u} R) ℤ).hom.naturality f.hom)

def moduleShiftAdd (a b : ℤ) :
    moduleShiftFunctor (A := A) (a + b) ≅ moduleShiftFunctor a ⋙ moduleShiftFunctor b :=
  NatIso.ofComponents (fun M => moduleShiftAddIso M a b) (by
    intro M N f
    apply Mod_.hom_ext
    simpa only [Functor.comp_map, Mod_.comp_hom', moduleShiftFunctor_map_hom,
      moduleShiftAddIso_hom_hom] using
      (shiftFunctorAdd (Complex.{u, u} R) a b).hom.naturality f.hom)

@[simp] theorem leftModule_eqToHom_hom {M N : LeftModule A} (h : M = N) :
    (eqToHom h).hom = eqToHom (congrArg (fun M : LeftModule A => M.X) h) := by
  subst N
  rfl

def moduleShiftCore : ShiftMkCore (LeftModule A) ℤ := {
    F := moduleShiftFunctor
    zero := moduleShiftZero
    add := moduleShiftAdd
    assoc_hom_app := by
      intro a b c M
      apply Mod_.hom_ext
      simp only [Mod_.comp_hom', moduleShiftFunctor_map_hom, leftModule_eqToHom_hom]
      change (shiftFunctorAdd (Complex.{u, u} R) (a + b) c).hom.app M.X ≫
        (CategoryTheory.shiftFunctor (Complex.{u, u} R) c).map
          ((shiftFunctorAdd (Complex.{u, u} R) a b).hom.app M.X) =
        eqToHom (show M.X⟦(a + b) + c⟧ = M.X⟦a + (b + c)⟧ by rw [add_assoc]) ≫
          (shiftFunctorAdd (Complex.{u, u} R) a (b + c)).hom.app M.X ≫
            (shiftFunctorAdd (Complex.{u, u} R) b c).hom.app (M.X⟦a⟧)
      simpa only [shiftFunctorAdd', Iso.trans_hom, NatTrans.comp_app,
        eqToIso.hom, eqToHom_app, Category.assoc] using
        shiftFunctorAdd_assoc_hom_app a b c M.X
    zero_add_hom_app := by
      intro n M
      apply Mod_.hom_ext
      simp only [Mod_.comp_hom', moduleShiftFunctor_map_hom, leftModule_eqToHom_hom]
      exact shiftFunctorAdd_zero_add_hom_app n M.X
    add_zero_hom_app := by
      intro n M
      apply Mod_.hom_ext
      simp only [Mod_.comp_hom', leftModule_eqToHom_hom]
      exact shiftFunctorAdd_add_zero_hom_app n M.X }

instance leftModuleHasShift : HasShift (LeftModule A) ℤ :=
  hasShiftMk (LeftModule A) ℤ moduleShiftCore

instance moduleShiftFunctor_additive (n : ℤ) : (moduleShiftFunctor (A := A) n).Additive := by
  letI : (moduleShiftFunctor (A := A) n ⋙ forgetModule A).Additive :=
    Functor.additive_of_iso (moduleShiftForgetIso (A := A) n).symm
  exact Functor.additive_of_comp_faithful _ (forgetModule A)

instance moduleShiftFunctor_linear (n : ℤ) : (moduleShiftFunctor (A := A) n).Linear R := by
  letI : (moduleShiftFunctor (A := A) n ⋙ forgetModule A).Linear R :=
    Functor.linear_of_iso R (moduleShiftForgetIso (A := A) n).symm
  constructor
  intro M N f r
  apply (forgetModule A).map_injective
  have h := (moduleShiftFunctor (A := A) n ⋙ forgetModule A).map_smul r f
  simpa only [Functor.comp_map, ← (forgetModule A).map_smul] using h

instance leftModuleShift_additive (n : ℤ) :
    (CategoryTheory.shiftFunctor (LeftModule A) n).Additive :=
  inferInstanceAs ((moduleShiftFunctor (A := A) n).Additive)

instance leftModuleShift_linear (n : ℤ) :
    (CategoryTheory.shiftFunctor (LeftModule A) n).Linear R :=
  inferInstanceAs ((moduleShiftFunctor (A := A) n).Linear R)

theorem moduleShiftFunctor_quasiIso_iff {M N : LeftModule A} (f : M ⟶ N) (n : ℤ) :
    IsQuasiIso ((moduleShiftFunctor (A := A) n).map f) ↔ IsQuasiIso f := by
  change QuasiIso ((moduleShiftFunctor (A := A) n).map f).hom ↔ QuasiIso f.hom
  rw [moduleShiftFunctor_map_hom]
  exact CochainComplex.quasiIso_shift_iff f.hom n

theorem ModuleHomotopic.moduleShift {M N : LeftModule A} {f g : M ⟶ N}
    (h : ModuleHomotopic f g) (n : ℤ) :
    ModuleHomotopic ((moduleShiftFunctor (A := A) n).map f)
      ((moduleShiftFunctor (A := A) n).map g) := by
  have ht := ModuleHomotopic.compRight
    (ModuleHomotopic.compLeft (shiftModuleIso M n).inv
      (h.tensorRight ((𝟙_ (Complex.{u, u} R))⟦n⟧))) (shiftModuleIso N n).hom
  simpa only [moduleShiftFunctor, Category.assoc] using ht

end DGAlgebra
