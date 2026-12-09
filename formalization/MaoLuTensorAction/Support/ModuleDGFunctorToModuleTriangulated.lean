import MaoLuTensorAction.Support.ModuleDGFunctorToModuleShift
import MaoLuTensorSupport.ModuleDGFunctorTriangle
import DGAlgebra.ModuleTriangulated

universe u
open CategoryTheory CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra.ModuleDGFunctorToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGFunctorToModule A B)

theorem coneHom_proj {M N : LeftModule A} (f : M ⟶ N) :
    F.coneHom f ≫ F.toFunctor.map (moduleConeProj f) ≫ F.shiftHom M 1 =
      moduleConeProj (F.toFunctor.map f) := by
  apply Mod_.hom_ext
  change F.toUnderlying.coneHom f ≫ F.toUnderlying.toFunctor.map (moduleConeProj f) ≫
    F.toUnderlying.shiftHom M 1 = (moduleConeProj (F.toFunctor.map f)).hom
  have h := F.toUnderlying.coneHom_proj f
  erw [mappingCone_triangle_mor₃_eq (F.toFunctor.map f), neg_neg] at h
  exact h

def standardTriangleIso {M N : LeftModule A} (f : M ⟶ N) :
    letI := F.commShift
    moduleStandardTriangle (F.toFunctor.map f) ≅ F.toFunctor.mapTriangle.obj (moduleStandardTriangle f) := by
  letI := F.commShift
  dsimp only [Functor.mapTriangle_obj, moduleStandardTriangle]
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (F.coneIso f) ?_ ?_ ?_
  · change F.toFunctor.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.toFunctor.map f
    rw [Category.comp_id, Category.id_comp]
  · change moduleConeInr (F.toFunctor.map f) ≫ F.coneHom f = 𝟙 _ ≫ F.toFunctor.map (moduleConeInr f)
    rw [Category.id_comp]
    exact moduleConeInr_desc _ _ _ _
  · change moduleConeProj (F.toFunctor.map f) ≫ (shiftFunctor (LeftModule B) (1 : ℤ)).map (𝟙 _) =
      F.coneHom f ≫ (F.toFunctor.map (moduleConeProj f) ≫ F.shiftHom M 1)
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (F.coneHom_proj f).symm

instance toHomotopy_commShift : F.toHomotopy.CommShift ℤ := by
  letI := F.commShift
  unfold toHomotopy
  exact CategoryTheory.Quotient.liftCommShift _ _ _ _

theorem toHomotopyFactors_commShift :
    letI := F.commShift
    NatTrans.CommShift F.toHomotopyFactors.hom ℤ := by
  letI := F.commShift
  unfold toHomotopyFactors
  exact CategoryTheory.Quotient.liftCommShift_compatibility _ _ _ _

def homotopyStandardIso {M N : LeftModule A} (f : M ⟶ N) :
    F.toHomotopy.mapTriangle.obj (homotopyStandardTriangle f) ≅
      homotopyStandardTriangle (F.toFunctor.map f) := by
  letI := F.commShift
  letI := F.toHomotopyFactors_commShift
  exact ((Functor.mapTriangleCompIso (toModuleHomotopy A) F.toHomotopy).symm.app
      (moduleStandardTriangle f)) ≪≫
    ((Functor.mapTriangleIso F.toHomotopyFactors).app (moduleStandardTriangle f)) ≪≫
      ((Functor.mapTriangleCompIso F.toFunctor (toModuleHomotopy B)).app (moduleStandardTriangle f)) ≪≫
        (toModuleHomotopy B).mapTriangle.mapIso (F.standardTriangleIso f).symm

instance toHomotopy_isTriangulated : F.toHomotopy.IsTriangulated where
  map_distinguished T hT := by
    change moduleDistinguishedTriangles A T at hT
    obtain ⟨M, N, f, ⟨e⟩⟩ := hT
    exact isomorphic_distinguished _ (moduleStandardTriangle_distinguished (F.toFunctor.map f)) _
      (F.toHomotopy.mapTriangle.mapIso e ≪≫ F.homotopyStandardIso f)

end DGAlgebra.ModuleDGFunctorToModule
