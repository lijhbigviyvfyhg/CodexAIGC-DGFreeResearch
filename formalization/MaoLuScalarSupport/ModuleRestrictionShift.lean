import MaoLuScalarSupport.ModuleRestrictionEnriched
import DGAlgebra.ModuleShiftForget
import DGAlgebra.ModuleTransport

universe u
set_option maxHeartbeats 300000
open CategoryTheory MonoidalCategory
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def restrictScalarsShiftIso (u : A ⟶ B) (M : LeftModule B) (n : ℤ) :
    (restrictScalars u).obj (shiftModule M n) ≅ shiftModule ((restrictScalars u).obj M) n := by
  let e : ((restrictScalars u).obj (shiftModule M n)).X ≅
      (shiftModule ((restrictScalars u).obj M) n).X := Iso.refl _
  letI : IsMod_Hom A.X e.hom :=
    (isModHom_iff_actionComponent (M := (restrictScalars u).obj (shiftModule M n))
      (N := shiftModule ((restrictScalars u).obj M) n) e.hom).2 (by
        intro i j q h
        change actionComponent ((restrictScalars u).obj (shiftModule M n)) i j q h ≫ 𝟙 _ =
          (A.X.X i ◁ 𝟙 _) ≫ actionComponent (shiftModule ((restrictScalars u).obj M) n) i j q h
        simp only [Category.comp_id, whiskerLeft_id, Category.id_comp]
        rw [restrictScalars_actionComponent, shiftModule_actionComponent,
          shiftModule_actionComponent, restrictScalars_actionComponent, Linear.comp_units_smul]
        rfl)
  exact InternalModule.isoOfUnderlyingIso e

@[simp]
theorem restrictScalarsShiftIso_hom_hom (u : A ⟶ B) (M : LeftModule B) (n : ℤ) :
    (restrictScalarsShiftIso u M n).hom.hom = 𝟙 (M.X⟦n⟧) := rfl

@[simp]
theorem restrictScalarsShiftIso_inv_hom (u : A ⟶ B) (M : LeftModule B) (n : ℤ) :
    (restrictScalarsShiftIso u M n).inv.hom = 𝟙 (M.X⟦n⟧) := rfl

def restrictScalarsShiftFunctorIso (u : A ⟶ B) (n : ℤ) :
    shiftFunctor (LeftModule B) n ⋙ restrictScalars u ≅
      restrictScalars u ⋙ shiftFunctor (LeftModule A) n :=
  NatIso.ofComponents (fun M => restrictScalarsShiftIso u M n) (by
    intro M N f
    apply Mod_.hom_ext
    change ((moduleShiftFunctor (A := B) n).map f).hom ≫ (restrictScalarsShiftIso u N n).hom.hom =
      (restrictScalarsShiftIso u M n).hom.hom ≫
        ((moduleShiftFunctor (A := A) n).map ((restrictScalars u).map f)).hom
    rw [restrictScalarsShiftIso_hom_hom, restrictScalarsShiftIso_hom_hom,
      moduleShiftFunctor_map_hom, moduleShiftFunctor_map_hom]
    change (f.hom⟦n⟧') ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom⟦n⟧')
    simp only [Category.comp_id, Category.id_comp])

instance restrictScalars_commShift (u : A ⟶ B) : (restrictScalars u).CommShift ℤ where
  iso := restrictScalarsShiftFunctorIso u
  zero := by
    apply Iso.ext
    apply NatTrans.ext
    funext M
    apply Mod_.hom_ext
    change 𝟙 _ = (moduleShiftZeroIso M).hom.hom ≫
      (moduleShiftZeroIso ((restrictScalars u).obj M)).inv.hom
    rw [moduleShiftZeroIso_hom_hom, moduleShiftZeroIso_inv_hom]
    change 𝟙 (M.X⟦(0 : ℤ)⟧) = (shiftFunctorZero (Complex R) ℤ).hom.app M.X ≫
      (shiftFunctorZero (Complex R) ℤ).inv.app M.X
    exact (Iso.hom_inv_id_app _ _).symm
  add a b := by
    apply Iso.ext
    apply NatTrans.ext
    funext M
    rw [Functor.CommShift.isoAdd_hom_app]
    apply Mod_.hom_ext
    change 𝟙 _ = (moduleShiftAddIso M a b).hom.hom ≫
      (restrictScalarsShiftIso u (shiftModule M a) b).hom.hom ≫
        ((moduleShiftFunctor (A := A) b).map (restrictScalarsShiftIso u M a).hom).hom ≫
          (moduleShiftAddIso ((restrictScalars u).obj M) a b).inv.hom
    rw [moduleShiftAddIso_hom_hom, moduleShiftAddIso_inv_hom,
      restrictScalarsShiftIso_hom_hom, moduleShiftFunctor_map_hom,
      restrictScalarsShiftIso_hom_hom]
    change 𝟙 (M.X⟦a + b⟧) = (shiftFunctorAdd (Complex R) a b).hom.app M.X ≫
      𝟙 _ ≫ (shiftFunctor (Complex R) b).map (𝟙 (M.X⟦a⟧)) ≫
        (shiftFunctorAdd (Complex R) a b).inv.app M.X
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Iso.hom_inv_id_app]

end DGAlgebra
