import MaoLuTensorSupport.ModuleDGAdjunctionHomotopy
import MaoLuTensorSupport.ComplexInjectiveResolution
import MaoLuDGSupport.RelativeTensorHomAdjunction
import MaoLuDGSupport.RelativeTensorDGFunctor

universe u
open CategoryTheory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def relativeTensorHomHomotopy (M : RightModule A) :
    HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) ⥤ ModuleHomotopyCategory A :=
  (relativeTensorDGFunctor M).rightAdjointHomotopy (relativeTensorHomAdjunction M)

def relativeTensorHomHomotopyAdjunction (M : RightModule A) :
    relativeTensorHomotopyCovariant M ⊣ relativeTensorHomHomotopy M :=
  (relativeTensorDGFunctor M).homotopyAdjunction (relativeTensorHomAdjunction M)

instance relativeTensorHomHomotopy_additive (M : RightModule A) : (relativeTensorHomHomotopy M).Additive :=
  ModuleDGFunctor.rightAdjointHomotopy_additive _ _

instance relativeTensorHomHomotopy_linear (M : RightModule A) : (relativeTensorHomHomotopy M).Linear R :=
  ModuleDGFunctor.rightAdjointHomotopy_linear _ _

instance relativeTensorHomHomotopy_commShift (M : RightModule A) : (relativeTensorHomHomotopy M).CommShift ℤ :=
  ModuleDGFunctor.rightAdjointHomotopy_commShift _ _

instance relativeTensorHomHomotopy_isTriangulated (M : RightModule A) : (relativeTensorHomHomotopy M).IsTriangulated :=
  ModuleDGFunctor.rightAdjointHomotopy_isTriangulated _ _

theorem isKInjective_relativeTensorHomModule (M : RightModule A) (hM : IsRightKFlat M)
    (I : Complex.{u,u} R) (hI : IsComplexKInjective I) : IsKInjective (relativeTensorHomModule M I) := by
  apply (isKInjective_iff _).2
  rintro ⟨N⟩ hN
  exact (((relativeTensorHomHomotopyAdjunction M).homEquiv
    ((toModuleHomotopy A).obj N)
      ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj I)).subsingleton_congr).1
    (hI (relativeTensor M N) (hM N ((moduleAcyclic_iff_underlying _).1 hN)))

end DGAlgebra
