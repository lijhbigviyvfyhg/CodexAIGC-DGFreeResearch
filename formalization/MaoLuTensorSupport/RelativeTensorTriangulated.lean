import MaoLuTensorSupport.ModuleDGFunctorTriangulated
import MaoLuTensorSupport.RelativeTensorOppositeDGFunctor
import MaoLuDGSupport.RelativeTensorLinear

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

instance relativeTensorHomotopyCovariant_commShift (M : RightModule A) :
    (relativeTensorHomotopyCovariant M).CommShift ℤ :=
  ModuleDGFunctor.toHomotopy_commShift (relativeTensorDGFunctor M)

instance relativeTensorHomotopyCovariant_isTriangulated (M : RightModule A) :
    (relativeTensorHomotopyCovariant M).IsTriangulated :=
  ModuleDGFunctor.toHomotopy_isTriangulated (relativeTensorDGFunctor M)

instance relativeTensorHomotopyFunctor_obj_commShift (M : ModuleHomotopyCategory (oppositeAlgebra A)) :
    ((relativeTensorHomotopyFunctor A).obj M).CommShift ℤ :=
  relativeTensorHomotopyCovariant_commShift ((rightModuleOppositeEquivalence A).inverse.obj M.as)

instance relativeTensorHomotopyFunctor_obj_isTriangulated (M : ModuleHomotopyCategory (oppositeAlgebra A)) :
    ((relativeTensorHomotopyFunctor A).obj M).IsTriangulated :=
  relativeTensorHomotopyCovariant_isTriangulated ((rightModuleOppositeEquivalence A).inverse.obj M.as)

def relativeTensorHomotopyOppositeModel (N : ModuleHomotopyCategory A) :
    ModuleHomotopyCategory (oppositeAlgebra A) ⥤ HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) :=
  (relativeTensorOppositeDGFunctor N.as).toHomotopy

instance relativeTensorHomotopyOppositeModel_commShift (N : ModuleHomotopyCategory A) :
    (relativeTensorHomotopyOppositeModel N).CommShift ℤ :=
  ModuleDGFunctor.toHomotopy_commShift (relativeTensorOppositeDGFunctor N.as)

instance relativeTensorHomotopyOppositeModel_isTriangulated (N : ModuleHomotopyCategory A) :
    (relativeTensorHomotopyOppositeModel N).IsTriangulated :=
  ModuleDGFunctor.toHomotopy_isTriangulated (relativeTensorOppositeDGFunctor N.as)

def relativeTensorHomotopyOppositeIso (N : ModuleHomotopyCategory A) :
    (relativeTensorHomotopyFunctor A).flip.obj N ≅ relativeTensorHomotopyOppositeModel N :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    rintro ⟨M⟩ ⟨M'⟩ f
    obtain ⟨f, rfl⟩ := (toModuleHomotopy (oppositeAlgebra A)).map_surjective f
    change (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (relativeTensorMap ((rightModuleOppositeEquivalence A).inverse.map f) (𝟙 N.as)) ≫ 𝟙 _ =
      𝟙 _ ≫ (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (relativeTensorMap ((rightModuleOppositeEquivalence A).inverse.map f) (𝟙 N.as))
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

instance relativeTensorHomotopyFunctor_flip_obj_commShift (N : ModuleHomotopyCategory A) :
    ((relativeTensorHomotopyFunctor A).flip.obj N).CommShift ℤ :=
  Functor.CommShift.ofIso (relativeTensorHomotopyOppositeIso N).symm ℤ

instance relativeTensorHomotopyOppositeIso_inv_commShift (N : ModuleHomotopyCategory A) :
    NatTrans.CommShift (relativeTensorHomotopyOppositeIso N).symm.hom ℤ :=
  Functor.CommShift.ofIso_compatibility (relativeTensorHomotopyOppositeIso N).symm ℤ

instance relativeTensorHomotopyFunctor_flip_obj_isTriangulated (N : ModuleHomotopyCategory A) :
    ((relativeTensorHomotopyFunctor A).flip.obj N).IsTriangulated :=
  Functor.isTriangulated_of_iso (relativeTensorHomotopyOppositeIso N).symm

end DGAlgebra
