import MaoLuDGSupport.BaseDerivedEquivalence
import MaoLuTensorSupport.ComplexInjectiveResolution
import MaoLuDGSupport.ModuleInjectiveSectionStructure
import MaoLuTensorSupport.ComplexDerivedLinear
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

universe u v
open CategoryTheory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def complexDerivedFreeFactors :
    freeModuleHomotopyFunctor (baseAlgebra R) ⋙
        (homotopyToDerived (baseAlgebra R) ⋙ baseDerivedEquivalence.functor) ≅
      DerivedCategory.Qh (C := ModuleCat R) :=
  Functor.isoWhiskerLeft (freeModuleHomotopyFunctor (baseAlgebra R))
      baseDerivedEquivalenceHomotopyFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight baseModuleHomotopyEquivalence.unitIso.symm DerivedCategory.Qh ≪≫
    Functor.leftUnitor _

def complexInjectiveSection :
    DerivedCategory (ModuleCat R) ⥤ HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) :=
  baseDerivedEquivalence.inverse ⋙ injectiveDerivedSection (baseAlgebra R) ⋙
    forgetModuleHomotopyFunctor (baseAlgebra R)

def complexInjectiveSectionAdjunction : DerivedCategory.Qh (C := ModuleCat R) ⊣ complexInjectiveSection :=
  (((freeModuleHomotopyAdjunction (baseAlgebra R)).comp
    (injectiveDerivedSectionAdjunction (baseAlgebra R))).comp baseDerivedEquivalence.toAdjunction).ofNatIsoLeft
      (Functor.associator _ _ _ ≪≫ complexDerivedFreeFactors)

instance complexInjectiveSection_full : (complexInjectiveSection (R := R)).Full := by
  dsimp [complexInjectiveSection]
  infer_instance

instance complexInjectiveSection_faithful : (complexInjectiveSection (R := R)).Faithful := by
  dsimp [complexInjectiveSection]
  infer_instance

theorem complexInjectiveSection_injective (X : DerivedCategory (ModuleCat R)) :
    IsComplexKInjective ((complexInjectiveSection.obj X).as) :=
  isComplexKInjective_of_baseModule ((isKInjective_iff _).2
    (injectiveDerivedSection_injective (baseAlgebra R) (baseDerivedEquivalence.inverse.obj X)))

theorem complexInjectiveSectionUnit_quasiIso
    (K : HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)) :
    HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ) (complexInjectiveSectionAdjunction.unit.app K) := by
  apply (DerivedCategory.isIso_Qh_map_iff _).1
  let adj := complexInjectiveSectionAdjunction (R := R)
  haveI : IsIso (adj.counit.app (DerivedCategory.Qh.obj K)) := inferInstance
  have heq : DerivedCategory.Qh.map (adj.unit.app K) = inv (adj.counit.app (DerivedCategory.Qh.obj K)) :=
    (IsIso.inv_eq_of_inv_hom_id (adj.left_triangle_components K)).symm
  rw [heq]
  infer_instance

instance complexInjectiveSection_additive : (complexInjectiveSection (R := R)).Additive :=
  complexInjectiveSectionAdjunction.right_adjoint_additive

instance complexInjectiveSection_linear : (complexInjectiveSection (R := R)).Linear R :=
  adjunction_right_linear R complexInjectiveSectionAdjunction

instance complexInjectiveSection_commShift : (complexInjectiveSection (R := R)).CommShift ℤ :=
  complexInjectiveSectionAdjunction.rightAdjointCommShift ℤ

instance complexInjectiveSectionAdjunction_commShift : (complexInjectiveSectionAdjunction (R := R)).CommShift ℤ :=
  complexInjectiveSectionAdjunction.commShift_of_leftAdjoint ℤ

instance complexInjectiveSection_isTriangulated : (complexInjectiveSection (R := R)).IsTriangulated :=
  complexInjectiveSectionAdjunction.isTriangulated_rightAdjoint

end DGAlgebra
