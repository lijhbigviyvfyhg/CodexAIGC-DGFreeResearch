import MaoLuKoszulExact.FullHomDGContravariant
import MaoLuKoszulExact.ReuseContraTriangulated

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDual MaoLuKoszulFunctors
open CategoryTheory.Pretriangulated.Opposite
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- The enriched construction descends to the already fixed actual Hom functor. -/
def fullHomHomotopyComparison (M : Bimod A B) :
    (fullHomDGContravariant M).toHomotopy ≅ homOpHomotopyFunctor M :=
  Iso.refl _

instance homOpHomotopyFunctor_commShift (M : Bimod A B) :
    (homOpHomotopyFunctor M).CommShift ℤ :=
  Functor.CommShift.ofIso (fullHomHomotopyComparison M) ℤ

instance fullHomHomotopyComparison_commShift (M : Bimod A B) :
    NatTrans.CommShift (fullHomHomotopyComparison M).hom ℤ :=
  Functor.CommShift.ofIso_compatibility (fullHomHomotopyComparison M) ℤ

instance homOpHomotopyFunctor_triangulated (M : Bimod A B) :
    (homOpHomotopyFunctor M).IsTriangulated :=
  Functor.isTriangulated_of_iso (fullHomHomotopyComparison M)

end
end MaoLuKoszulExact
