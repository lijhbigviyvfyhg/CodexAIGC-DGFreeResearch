import MaoLuDGSupport.RelativeTensorHomAdjunction
import DGAlgebra.ModuleTensor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

universe u
open CategoryTheory MonoidalCategory Limits
open scoped Mod_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

@[reassoc]
theorem relativeTensorRightRelation_assoc (M : RightModule A) (N : LeftModule A) (T : Complex.{u,u} R) :
    (relativeTensorActionRight M N ▷ T) ≫ (α_ M.X N.X T).hom =
      (α_ (M.X ⊗ A.X) N.X T).hom ≫ relativeTensorActionRight M (InternalModule.rightTensor N T) :=
  associator_naturality_left M.actRight N.X T

@[reassoc]
theorem relativeTensorLeftRelation_assoc (M : RightModule A) (N : LeftModule A) (T : Complex.{u,u} R) :
    (relativeTensorActionLeft M N ▷ T) ≫ (α_ M.X N.X T).hom =
      (α_ (M.X ⊗ A.X) N.X T).hom ≫ relativeTensorActionLeft M (InternalModule.rightTensor N T) := by
  change (((α_ M.X A.X N.X).hom ≫ M.X ◁ actionMap N) ▷ T) ≫ (α_ M.X N.X T).hom =
    (α_ (M.X ⊗ A.X) N.X T).hom ≫ (α_ M.X A.X (N.X ⊗ T)).hom ≫
      M.X ◁ ((α_ A.X N.X T).inv ≫ (actionMap N ▷ T))
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle]
  have hcoh : ((α_ M.X A.X N.X).hom ▷ T) ≫ (α_ M.X (A.X ⊗ N.X) T).hom =
      (α_ (M.X ⊗ A.X) N.X T).hom ≫ (α_ M.X A.X (N.X ⊗ T)).hom ≫ M.X ◁ (α_ A.X N.X T).inv := by
    monoidal
  rw [← Category.assoc, hcoh]
  simp only [whiskerLeft_comp, Category.assoc]

def relativeTensorRightTensorCoforkIsColimit (M : RightModule A) (N : LeftModule A) (T : Complex.{u,u} R) :
    IsColimit (Cofork.ofπ (relativeTensorπ M N ▷ T)
      (show (relativeTensorActionRight M N ▷ T) ≫ (relativeTensorπ M N ▷ T) =
        (relativeTensorActionLeft M N ▷ T) ≫ (relativeTensorπ M N ▷ T) by
          rw [← comp_whiskerRight, ← comp_whiskerRight, relativeTensor_balanced])) :=
  isColimitOfHasCoequalizerOfPreservesColimit (tensorRight T)
    (relativeTensorActionRight M N) (relativeTensorActionLeft M N)

def relativeTensorRightTensorHom (M : RightModule A) (N : LeftModule A) (T : Complex.{u,u} R) :
    relativeTensor M N ⊗ T ⟶ relativeTensor M (InternalModule.rightTensor N T) :=
  Cofork.IsColimit.desc (relativeTensorRightTensorCoforkIsColimit M N T)
    ((α_ M.X N.X T).hom ≫ relativeTensorπ M (InternalModule.rightTensor N T)) (by
      rw [← Category.assoc, ← Category.assoc, relativeTensorRightRelation_assoc,
        relativeTensorLeftRelation_assoc]
      simp only [Category.assoc]
      rw [relativeTensor_balanced])

@[reassoc (attr := simp)]
theorem relativeTensorRightTensorHom_π (M : RightModule A) (N : LeftModule A) (T : Complex.{u,u} R) :
    (relativeTensorπ M N ▷ T) ≫ relativeTensorRightTensorHom M N T =
      (α_ M.X N.X T).hom ≫ relativeTensorπ M (InternalModule.rightTensor N T) :=
  Cofork.IsColimit.π_desc' (relativeTensorRightTensorCoforkIsColimit M N T) _ _

def relativeTensorRightTensorInv (M : RightModule A) (N : LeftModule A) (T : Complex.{u,u} R) :
    relativeTensor M (InternalModule.rightTensor N T) ⟶ relativeTensor M N ⊗ T :=
  relativeTensorDesc M (InternalModule.rightTensor N T)
    ((α_ M.X N.X T).inv ≫ (relativeTensorπ M N ▷ T)) (by
      apply (cancel_epi (α_ (M.X ⊗ A.X) N.X T).hom).1
      simp only [← Category.assoc]
      rw [← relativeTensorRightRelation_assoc, ← relativeTensorLeftRelation_assoc]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight, ← comp_whiskerRight, relativeTensor_balanced])

@[reassoc (attr := simp)]
theorem relativeTensorRightTensorInv_π (M : RightModule A) (N : LeftModule A) (T : Complex.{u,u} R) :
    relativeTensorπ M (InternalModule.rightTensor N T) ≫ relativeTensorRightTensorInv M N T =
      (α_ M.X N.X T).inv ≫ (relativeTensorπ M N ▷ T) :=
  relativeTensorπ_desc _ _ _ _

def relativeTensorRightTensorIso (M : RightModule A) (N : LeftModule A) (T : Complex.{u,u} R) :
    relativeTensor M N ⊗ T ≅ relativeTensor M (InternalModule.rightTensor N T) where
  hom := relativeTensorRightTensorHom M N T
  inv := relativeTensorRightTensorInv M N T
  hom_inv_id := by
    apply Cofork.IsColimit.hom_ext (relativeTensorRightTensorCoforkIsColimit M N T)
    change (relativeTensorπ M N ▷ T) ≫ (relativeTensorRightTensorHom M N T ≫
      relativeTensorRightTensorInv M N T) = (relativeTensorπ M N ▷ T) ≫ 𝟙 _
    rw [← Category.assoc, relativeTensorRightTensorHom_π, Category.assoc,
      relativeTensorRightTensorInv_π, Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    apply relativeTensor_hom_ext M (InternalModule.rightTensor N T)
    rw [← Category.assoc, relativeTensorRightTensorInv_π, Category.assoc,
      relativeTensorRightTensorHom_π, Iso.inv_hom_id_assoc, Category.comp_id]

end DGAlgebra
