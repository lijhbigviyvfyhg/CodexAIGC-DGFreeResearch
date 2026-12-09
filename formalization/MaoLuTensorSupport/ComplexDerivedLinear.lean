import DGAlgebra.DerivedLinear

universe u v
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] [HasDerivedCategory.{v} (ModuleCat.{u} R)]

instance nativeDerivedCategoryLinear : Linear R (DerivedCategory (ModuleCat R)) :=
  Localization.linear R DerivedCategory.Qh (HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ))

instance nativeDerivedQh_linear : (DerivedCategory.Qh (C := ModuleCat R)).Linear R :=
  Localization.functor_linear R DerivedCategory.Qh
    (HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ))

instance nativeDerivedQ_linear : (DerivedCategory.Q (C := ModuleCat R)).Linear R :=
  Functor.linear_of_iso _ (DerivedCategory.quotientCompQhIso (ModuleCat R))

end DGAlgebra
