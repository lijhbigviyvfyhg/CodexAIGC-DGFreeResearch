import MaoLuScalarSupport.ModuleRestrictionShift
import DGAlgebra.ModuleStandardTriangle

universe u
set_option maxHeartbeats 300000
open CategoryTheory CategoryTheory.Pretriangulated MonoidalCategory CochainComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def restrictScalarsConeIso (u : A ⟶ B) {M N : LeftModule B} (f : M ⟶ N) :
    (restrictScalars u).obj (moduleCone f) ≅ moduleCone ((restrictScalars u).map f) := by
  let e : ((restrictScalars u).obj (moduleCone f)).X ≅
      (moduleCone ((restrictScalars u).map f)).X := Iso.refl _
  letI : IsMod_Hom A.X e.hom :=
    (isModHom_iff_actionComponent (M := (restrictScalars u).obj (moduleCone f))
      (N := moduleCone ((restrictScalars u).map f)) e.hom).2 (by
        intro i j q h
        change actionComponent ((restrictScalars u).obj (moduleCone f)) i j q h ≫ 𝟙 _ =
          (A.X.X i ◁ 𝟙 _) ≫ actionComponent (moduleCone ((restrictScalars u).map f)) i j q h
        simp only [Category.comp_id, whiskerLeft_id, Category.id_comp]
        rw [restrictScalars_actionComponent, moduleCone_actionComponent, moduleCone_actionComponent]
        simp only [coneActionComponent, restrictScalars_actionComponent, Preadditive.comp_add,
          Linear.comp_units_smul, Category.assoc, ← whisker_exchange_assoc]
        rfl)
  exact InternalModule.isoOfUnderlyingIso e

@[simp]
theorem restrictScalarsConeIso_hom_hom (u : A ⟶ B) {M N : LeftModule B} (f : M ⟶ N) :
    (restrictScalarsConeIso u f).hom.hom = 𝟙 (mappingCone f.hom) := rfl

@[simp]
theorem restrictScalarsConeIso_inv_hom (u : A ⟶ B) {M N : LeftModule B} (f : M ⟶ N) :
    (restrictScalarsConeIso u f).inv.hom = 𝟙 (mappingCone f.hom) := rfl

def restrictScalarsStandardTriangleIso (u : A ⟶ B) {M N : LeftModule B} (f : M ⟶ N) :
    (restrictScalars u).mapTriangle.obj (moduleStandardTriangle f) ≅
      moduleStandardTriangle ((restrictScalars u).map f) := by
  dsimp only [Functor.mapTriangle_obj, moduleStandardTriangle]
  refine Triangle.isoMk _ _ (Iso.refl ((restrictScalars u).obj M))
    (Iso.refl ((restrictScalars u).obj N)) (restrictScalarsConeIso u f) ?_ ?_ ?_
  · change (restrictScalars u).map f ≫ 𝟙 _ = 𝟙 _ ≫ (restrictScalars u).map f
    simp only [Category.comp_id, Category.id_comp]
  · apply Mod_.hom_ext
    change (mappingCone.inr f.hom) ≫ 𝟙 _ = 𝟙 _ ≫ (mappingCone.inr f.hom)
    simp only [Category.comp_id, Category.id_comp]
  · apply Mod_.hom_ext
    change ((moduleConeProj f).hom ≫ (restrictScalarsShiftIso u M 1).hom.hom) ≫
      ((moduleShiftFunctor (A := A) 1).map (𝟙 ((restrictScalars u).obj M))).hom =
        (restrictScalarsConeIso u f).hom.hom ≫ (moduleConeProj ((restrictScalars u).map f)).hom
    rw [restrictScalarsShiftIso_hom_hom, restrictScalarsConeIso_hom_hom,
      CategoryTheory.Functor.map_id]
    change ((coneProjectionUnderlying f) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ (coneProjectionUnderlying f)
    simp only [Category.comp_id, Category.id_comp]

end DGAlgebra
