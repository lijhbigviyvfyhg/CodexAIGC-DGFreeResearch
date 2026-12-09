import MaoLuTensorAction.Support.ModuleDGFunctorToModuleCone
import MaoLuTensorSupport.ModuleDGFunctorCommShift
import DGAlgebra.ModuleShiftForget

universe u
set_option maxHeartbeats 1000000
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctorToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGFunctorToModule A B)

def shiftHom (M : LeftModule A) (n : ℤ) :
    F.toFunctor.obj (shiftModule M n) ⟶ shiftModule (F.toFunctor.obj M) n := by
  let g : (F.toFunctor.obj (shiftModule M n)).X ⟶ (F.toFunctor.obj M).X⟦n⟧ :=
    F.toUnderlying.shiftHom M n
  have hg : IsALinear (M := F.toFunctor.obj (shiftModule M n))
      (N := shiftModule (F.toFunctor.obj M) n) (Cochain.ofHom g) := by
    dsimp only [g, ModuleDGFunctor.shiftHom]
    rw [Cocycle.cochain_ofHom_homOf_eq_coe]
    exact (isALinear_rightShift_iff (M := F.toFunctor.obj (shiftModule M n)) (N := F.toFunctor.obj M)
      (F.map (moduleTranslationInv M n)).val n 0 (zero_add n)).2
      (F.map (moduleTranslationInv M n)).property
  exact Mod_.Hom.mk' g ((isALinear_ofHom_iff (M := F.toFunctor.obj (shiftModule M n))
    (N := shiftModule (F.toFunctor.obj M) n) g).1 hg).smul_hom

theorem shiftHom_hom (M : LeftModule A) (n : ℤ) :
    (F.shiftHom M n).hom = F.toUnderlying.shiftHom M n := rfl

def shiftIso (M : LeftModule A) (n : ℤ) :
    F.toFunctor.obj (shiftModule M n) ≅ shiftModule (F.toFunctor.obj M) n := by
  letI : Mod_Class B.X (F.toUnderlying.toFunctor.obj (shiftModule M n)) :=
    (F.toFunctor.obj (shiftModule M n)).mod
  letI : Mod_Class B.X ((F.toUnderlying.toFunctor.obj M)⟦n⟧) :=
    (shiftModule (F.toFunctor.obj M) n).mod
  letI : IsMod_Hom B.X (F.toUnderlying.shiftIso M n).hom := by
    change IsMod_Hom B.X (F.toUnderlying.shiftHom M n)
    rw [← F.shiftHom_hom M n]
    infer_instance
  exact InternalModule.isoOfUnderlyingIso (F.toUnderlying.shiftIso M n)

theorem shiftIso_hom_hom (M : LeftModule A) (n : ℤ) :
    (F.shiftIso M n).hom.hom = F.toUnderlying.shiftHom M n := rfl

theorem shiftFunctor_map_hom {M N : LeftModule B} (f : M ⟶ N) (n : ℤ) :
    ((shiftFunctor (LeftModule B) n).map f).hom =
      (shiftFunctor (Complex.{u,u} R) n).map f.hom :=
  moduleShiftFunctor_map_hom f n

theorem shiftFunctorAdd_inv_hom (M : LeftModule B) (a b : ℤ) :
    ((shiftFunctorAdd (LeftModule B) a b).inv.app M).hom =
      (shiftFunctorAdd (Complex.{u,u} R) a b).inv.app M.X :=
  moduleShiftAddIso_inv_hom M a b

theorem shiftHom_naturality {M N : LeftModule A} (f : M ⟶ N) (n : ℤ) :
    F.toFunctor.map (f⟦n⟧') ≫ F.shiftHom N n = F.shiftHom M n ≫ (F.toFunctor.map f)⟦n⟧' := by
  apply Mod_.hom_ext
  change (F.toUnderlying.toFunctor.map (f⟦n⟧')) ≫ (F.shiftHom N n).hom =
    (F.shiftHom M n).hom ≫ ((moduleShiftFunctor (A := B) n).map (F.toFunctor.map f)).hom
  rw [F.shiftHom_hom, F.shiftHom_hom, moduleShiftFunctor_map_hom]
  exact F.toUnderlying.shiftHom_naturality f n

def shiftNatIso (n : ℤ) : shiftFunctor (LeftModule A) n ⋙ F.toFunctor ≅
    F.toFunctor ⋙ shiftFunctor (LeftModule B) n :=
  NatIso.ofComponents (fun M => F.shiftIso M n) (fun {_ _} f => F.shiftHom_naturality f n)

theorem shiftNatIso_zero : F.shiftNatIso 0 = Functor.CommShift.isoZero F.toFunctor ℤ := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  change (F.shiftIso M 0).hom =
    F.toFunctor.map (moduleShiftZeroIso M).hom ≫ (moduleShiftZeroIso (F.toFunctor.obj M)).inv
  apply Mod_.hom_ext
  change F.toUnderlying.shiftHom M 0 =
    F.toUnderlying.toFunctor.map (moduleShiftZeroIso M).hom ≫ (moduleShiftZeroIso (F.toFunctor.obj M)).inv.hom
  rw [moduleShiftZeroIso_inv_hom]
  simpa only [ModuleDGFunctor.shiftNatIso, NatIso.ofComponents_hom_app,
    Functor.CommShift.isoZero_hom_app] using
      congrArg (fun e => e.hom.app M) F.toUnderlying.shiftNatIso_zero

theorem shiftNatIso_add (a b : ℤ) :
    F.shiftNatIso (a + b) = Functor.CommShift.isoAdd (F.shiftNatIso a) (F.shiftNatIso b) := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  rw [Functor.CommShift.isoAdd_hom_app]
  apply Mod_.hom_ext
  simp only [Mod_.comp_hom', shiftFunctor_map_hom,
    shiftNatIso, NatIso.ofComponents_hom_app, F.shiftIso_hom_hom,
    shiftFunctorAdd_inv_hom]
  simpa only [ModuleDGFunctor.shiftNatIso, NatIso.ofComponents_hom_app,
    Functor.CommShift.isoAdd_hom_app] using
      congrArg (fun e => e.hom.app M) (F.toUnderlying.shiftNatIso_add a b)

def commShift : F.toFunctor.CommShift ℤ where
  iso := F.shiftNatIso
  zero := F.shiftNatIso_zero
  add := F.shiftNatIso_add

end DGAlgebra.ModuleDGFunctorToModule
