import MaoLuKoszulDual
import MaoLuScalarSupport

namespace MaoLuScalar.Restriction
open CategoryTheory MonoidalCategory
noncomputable section
universe u v
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {A B C : Mon_ V}

abbrev restrictLeftObj (f : A ⟶ B) (M : Bimod B C) : Bimod A C :=
  DGAlgebra.InternalBimodule.restrictLeftObj f M

abbrev restrictRightObj (f : A ⟶ B) (M : Bimod C B) : Bimod C A :=
  DGAlgebra.InternalBimodule.restrictRightObj f M

end
end MaoLuScalar.Restriction
