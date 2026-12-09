import MaoLuTensorSupport.RelativeTensorTriangulated
import MaoLuTensorSupport.ModuleLTensor
import MaoLuDGSupport.ModuleProjectiveSectionTriangulated

universe u v
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)
variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def LTensorCovariantModel (X : HomotopyDerived (oppositeAlgebra A)) :
    HomotopyDerived A ⥤ DerivedCategory (ModuleCat R) :=
  projectiveDerivedSection A ⋙
    (relativeTensorHomotopyFunctor A).obj ((projectiveDerivedSection (oppositeAlgebra A)).obj X) ⋙
      DerivedCategory.Qh

instance LTensorCovariantModel_commShift (X : HomotopyDerived (oppositeAlgebra A)) :
    (LTensorCovariantModel A X).CommShift ℤ := by
  dsimp only [LTensorCovariantModel]
  infer_instance

instance LTensorCovariantModel_isTriangulated (X : HomotopyDerived (oppositeAlgebra A)) :
    (LTensorCovariantModel A X).IsTriangulated := by
  dsimp only [LTensorCovariantModel]
  infer_instance

def LTensorCovariantModelIso (X : HomotopyDerived (oppositeAlgebra A)) :
    (LTensor A).obj X ≅ LTensorCovariantModel A X :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro Y Y' f
    change DerivedCategory.Qh.map
        (((relativeTensorHomotopyFunctor A).map
          ((projectiveDerivedSection (oppositeAlgebra A)).map (𝟙 X))).app
            ((projectiveDerivedSection A).obj Y) ≫
          ((relativeTensorHomotopyFunctor A).obj ((projectiveDerivedSection (oppositeAlgebra A)).obj X)).map
            ((projectiveDerivedSection A).map f)) ≫ 𝟙 _ =
      𝟙 _ ≫ DerivedCategory.Qh.map
        (((relativeTensorHomotopyFunctor A).obj ((projectiveDerivedSection (oppositeAlgebra A)).obj X)).map
          ((projectiveDerivedSection A).map f))
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    simp only [NatTrans.id_app, Category.id_comp, Category.comp_id])

instance LTensor_obj_commShift (X : HomotopyDerived (oppositeAlgebra A)) :
    ((LTensor A).obj X).CommShift ℤ :=
  Functor.CommShift.ofIso (LTensorCovariantModelIso A X).symm ℤ

instance LTensorCovariantModelIso_inv_commShift (X : HomotopyDerived (oppositeAlgebra A)) :
    NatTrans.CommShift (LTensorCovariantModelIso A X).symm.hom ℤ :=
  Functor.CommShift.ofIso_compatibility (LTensorCovariantModelIso A X).symm ℤ

instance LTensor_obj_isTriangulated (X : HomotopyDerived (oppositeAlgebra A)) :
    ((LTensor A).obj X).IsTriangulated :=
  Functor.isTriangulated_of_iso (LTensorCovariantModelIso A X).symm

def LTensorOppositeModel (Y : HomotopyDerived A) :
    HomotopyDerived (oppositeAlgebra A) ⥤ DerivedCategory (ModuleCat R) :=
  projectiveDerivedSection (oppositeAlgebra A) ⋙
    (relativeTensorHomotopyFunctor A).flip.obj ((projectiveDerivedSection A).obj Y) ⋙ DerivedCategory.Qh

instance LTensorOppositeModel_commShift (Y : HomotopyDerived A) :
    (LTensorOppositeModel A Y).CommShift ℤ := by
  dsimp only [LTensorOppositeModel]
  infer_instance

instance LTensorOppositeModel_isTriangulated (Y : HomotopyDerived A) :
    (LTensorOppositeModel A Y).IsTriangulated := by
  dsimp only [LTensorOppositeModel]
  infer_instance

def LTensorOppositeModelIso (Y : HomotopyDerived A) :
    (LTensor A).flip.obj Y ≅ LTensorOppositeModel A Y :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X X' f
    change DerivedCategory.Qh.map
        (((relativeTensorHomotopyFunctor A).map ((projectiveDerivedSection (oppositeAlgebra A)).map f)).app
          ((projectiveDerivedSection A).obj Y) ≫
            ((relativeTensorHomotopyFunctor A).obj ((projectiveDerivedSection (oppositeAlgebra A)).obj X')).map
              ((projectiveDerivedSection A).map (𝟙 Y))) ≫ 𝟙 _ =
      𝟙 _ ≫ DerivedCategory.Qh.map
        (((relativeTensorHomotopyFunctor A).map ((projectiveDerivedSection (oppositeAlgebra A)).map f)).app
          ((projectiveDerivedSection A).obj Y))
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    simp only [Category.comp_id, Category.id_comp])

instance LTensor_flip_obj_commShift (Y : HomotopyDerived A) :
    ((LTensor A).flip.obj Y).CommShift ℤ :=
  Functor.CommShift.ofIso (LTensorOppositeModelIso A Y).symm ℤ

instance LTensorOppositeModelIso_inv_commShift (Y : HomotopyDerived A) :
    NatTrans.CommShift (LTensorOppositeModelIso A Y).symm.hom ℤ :=
  Functor.CommShift.ofIso_compatibility (LTensorOppositeModelIso A Y).symm ℤ

instance LTensor_flip_obj_isTriangulated (Y : HomotopyDerived A) :
    ((LTensor A).flip.obj Y).IsTriangulated :=
  Functor.isTriangulated_of_iso (LTensorOppositeModelIso A Y).symm

end DGAlgebra
