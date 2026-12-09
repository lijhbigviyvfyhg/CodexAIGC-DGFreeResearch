import MaoLuTensorAction.Support.BimoduleTensorDGFunctor
import MaoLuTensorAction.Support.AdjunctionShiftTransport
import MaoLuTensorAction.Support.DerivedBimoduleAdjunction
import Mathlib.CategoryTheory.Triangulated.Adjunction

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

instance bimoduleTensorHomotopy_commShift (P : Bimod B A) : (bimoduleTensorHomotopy P).CommShift ℤ :=
  inferInstanceAs (((bimoduleTensorDGFunctor P).toHomotopy).CommShift ℤ)

instance bimoduleTensorHomotopy_isTriangulated (P : Bimod B A) : (bimoduleTensorHomotopy P).IsTriangulated :=
  inferInstanceAs (((bimoduleTensorDGFunctor P).toHomotopy).IsTriangulated)

instance bimoduleHomHomotopy_commShift (P : Bimod B A) : (bimoduleHomHomotopy P).CommShift ℤ :=
  (bimoduleTensorHomotopyAdjunction P).rightAdjointCommShift ℤ

instance bimoduleTensorHomotopyAdjunction_commShift (P : Bimod B A) :
    (bimoduleTensorHomotopyAdjunction P).CommShift ℤ :=
  (bimoduleTensorHomotopyAdjunction P).commShift_of_leftAdjoint ℤ

instance bimoduleHomHomotopy_isTriangulated (P : Bimod B A) : (bimoduleHomHomotopy P).IsTriangulated :=
  (bimoduleTensorHomotopyAdjunction P).isTriangulated_rightAdjoint

instance derivedBimoduleTensor_commShift (P : Bimod B A) : (derivedBimoduleTensor P).CommShift ℤ :=
  inferInstanceAs ((projectiveDerivedSection A ⋙ (bimoduleTensorHomotopy P ⋙ homotopyToDerived B)).CommShift ℤ)

instance derivedBimoduleTensor_isTriangulated (P : Bimod B A) : (derivedBimoduleTensor P).IsTriangulated :=
  inferInstanceAs ((projectiveDerivedSection A ⋙ (bimoduleTensorHomotopy P ⋙ homotopyToDerived B)).IsTriangulated)

instance derivedBimoduleHom_commShift (P : Bimod B A) : (derivedBimoduleHom P).CommShift ℤ :=
  inferInstanceAs ((injectiveDerivedSection B ⋙ (bimoduleHomHomotopy P ⋙ homotopyToDerived A)).CommShift ℤ)

instance derivedBimoduleAdjunction_commShift (P : Bimod B A) : (derivedBimoduleAdjunction P).CommShift ℤ :=
  adjunctionOfNatIsoRight_commShift
    ((projectiveDerivedSectionAdjunction A).comp
      ((bimoduleTensorHomotopyAdjunction P).comp (injectiveDerivedSectionAdjunction B)))
    (Functor.associator _ _ _)

instance derivedBimoduleHom_isTriangulated (P : Bimod B A) : (derivedBimoduleHom P).IsTriangulated :=
  (derivedBimoduleAdjunction P).isTriangulated_rightAdjoint

end DGAlgebra
