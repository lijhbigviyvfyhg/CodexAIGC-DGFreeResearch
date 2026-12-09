import MaoLuDGSupport.AdjunctionLinear
import MaoLuTensorSupport.ComplexDerivedLinear
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

universe u v
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

instance complexShortComplexFunctor_linear (n : ℤ) :
    (HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℤ) n).Linear R where
  map_smul f r := by ext <;> rfl

instance complexHomologyFunctor_linear (n : ℤ) :
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n).Linear R :=
  inferInstanceAs ((HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℤ) n ⋙
    ShortComplex.homologyFunctor (ModuleCat R)).Linear R)

instance nativeHomotopyHomologyFunctor_linear (n : ℤ) :
    (HomotopyCategory.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n).Linear R := by
  let Q := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)
  let H := HomotopyCategory.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n
  letI : (Q ⋙ H).Linear R :=
    Functor.linear_of_iso _ (HomotopyCategory.homologyFunctorFactors (ModuleCat R) (ComplexShape.up ℤ) n).symm
  exact functor_linear_of_essSurj_comp R Q H

variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

instance nativeDerivedHomologyFunctor_linear (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat R) n).Linear R := by
  let Q := DerivedCategory.Qh (C := ModuleCat R)
  let W := HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ)
  let H := HomotopyCategory.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n
  let D := DerivedCategory.homologyFunctor (ModuleCat R) n
  letI : Localization.Lifting Q W H D :=
    ⟨DerivedCategory.homologyFunctorFactorsh (ModuleCat R) n⟩
  exact (Localization.functor_linear_iff Q W R H D).1 inferInstance

end DGAlgebra
