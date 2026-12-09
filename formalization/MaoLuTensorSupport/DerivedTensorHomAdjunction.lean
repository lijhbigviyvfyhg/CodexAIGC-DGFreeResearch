import MaoLuTensorSupport.ComplexInjectiveSection
import MaoLuTensorSupport.RelativeTensorHomHomotopy
import MaoLuTensorSupport.ModuleLTensorLinear

universe u v
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)
  [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def derivedTensorHomRight (X : HomotopyDerived (oppositeAlgebra A)) :
    DerivedCategory (ModuleCat R) ⥤ HomotopyDerived A :=
  complexInjectiveSection ⋙
    relativeTensorHomHomotopy ((rightModuleOppositeEquivalence A).inverse.obj
      ((projectiveDerivedSection (oppositeAlgebra A)).obj X).as) ⋙ homotopyToDerived A

def LTensorHomAdjunction (X : HomotopyDerived (oppositeAlgebra A)) :
    (LTensor A).obj X ⊣ derivedTensorHomRight A X :=
  (((projectiveDerivedSectionAdjunction A).comp
    (relativeTensorHomHomotopyAdjunction ((rightModuleOppositeEquivalence A).inverse.obj
      ((projectiveDerivedSection (oppositeAlgebra A)).obj X).as))).comp
        complexInjectiveSectionAdjunction).ofNatIsoLeft
          (Functor.associator _ _ _ ≪≫ (LTensorCovariantModelIso A X).symm)

instance derivedTensorHomRight_additive (X : HomotopyDerived (oppositeAlgebra A)) :
    (derivedTensorHomRight A X).Additive :=
  (LTensorHomAdjunction A X).right_adjoint_additive

instance derivedTensorHomRight_linear (X : HomotopyDerived (oppositeAlgebra A)) :
    (derivedTensorHomRight A X).Linear R :=
  adjunction_right_linear R (LTensorHomAdjunction A X)

instance derivedTensorHomRight_commShift (X : HomotopyDerived (oppositeAlgebra A)) :
    (derivedTensorHomRight A X).CommShift ℤ :=
  (LTensorHomAdjunction A X).rightAdjointCommShift ℤ

instance LTensorHomAdjunction_commShift (X : HomotopyDerived (oppositeAlgebra A)) :
    (LTensorHomAdjunction A X).CommShift ℤ :=
  (LTensorHomAdjunction A X).commShift_of_leftAdjoint ℤ

instance derivedTensorHomRight_isTriangulated (X : HomotopyDerived (oppositeAlgebra A)) :
    (derivedTensorHomRight A X).IsTriangulated :=
  (LTensorHomAdjunction A X).isTriangulated_rightAdjoint

def LTensorHomLinearEquiv (X : HomotopyDerived (oppositeAlgebra A))
    (N : HomotopyDerived A) (K : DerivedCategory (ModuleCat R)) :
    (((LTensor A).obj X).obj N ⟶ K) ≃ₗ[R] (N ⟶ (derivedTensorHomRight A X).obj K) :=
  adjunctionHomLinearEquiv R (LTensorHomAdjunction A X) N K

end DGAlgebra
