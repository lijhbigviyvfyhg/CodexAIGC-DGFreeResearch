import MaoLuDGSupport.ModuleHomotopyProducts
import MaoLuDGSupport.BaseModuleEquivalence
import MaoLuTensorSupport.ComplexInjectiveSection
import Mathlib.CategoryTheory.Adjunction.Limits

universe u v
open CategoryTheory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {S : Type u}

instance nativeHomotopy_hasCoproducts : HasCoproducts.{u} (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)) :=
  fun _ => Adjunction.hasColimitsOfShape_of_equivalence (baseModuleHomotopyEquivalence (R := R)).functor

instance nativeHomotopy_hasProducts : HasProducts.{u} (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)) :=
  fun _ => Adjunction.hasLimitsOfShape_of_equivalence (baseModuleHomotopyEquivalence (R := R)).functor

instance nativeHomotopyQuotient_preservesCoproductsOfShape :
    PreservesColimitsOfShape (Discrete S) (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)) := by
  letI : PreservesColimitsOfShape (Discrete S)
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ) ⋙ freeModuleHomotopyFunctor (baseAlgebra R)) :=
    preservesColimitsOfShape_of_natIso (freeModuleHomotopyFactors (baseAlgebra R)).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)) (freeModuleHomotopyFunctor (baseAlgebra R))

instance nativeHomotopyQuotient_preservesProductsOfShape :
    PreservesLimitsOfShape (Discrete S) (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)) := by
  letI : PreservesLimitsOfShape (Discrete S)
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ) ⋙ freeModuleHomotopyFunctor (baseAlgebra R)) :=
    preservesLimitsOfShape_of_natIso (freeModuleHomotopyFactors (baseAlgebra R)).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)) (freeModuleHomotopyFunctor (baseAlgebra R))

variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

instance nativeDerivedQh_isLeftAdjoint : (DerivedCategory.Qh (C := ModuleCat.{u} R)).IsLeftAdjoint :=
  complexInjectiveSectionAdjunction.isLeftAdjoint

end DGAlgebra

