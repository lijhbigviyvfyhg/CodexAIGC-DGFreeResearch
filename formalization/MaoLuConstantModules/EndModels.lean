import MaoLuConstantModules.DerivedEquivalence

namespace MaoLuConstantModules
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
noncomputable section
local instance (T : Type) [CommRing T] : HasDerivedCategory.{1} (ModuleCat.{0} T) :=
  HasDerivedCategory.standard _

def endOrdinaryModel1 (R : Type) [CommRing R] [Nontrivial R] :
    DGAlgebra.Derived (endDG1 R) ≌ DerivedCategory (ModuleCat (Truncated R 3)) :=
  (MaoLuScalar.endDerivedModel1 R).trans
    (ordinaryDerivedEquivalence (R := R) (S := Truncated R 3))

def endOrdinaryModel2 (R : Type) [CommRing R] [Nontrivial R] :
    DGAlgebra.Derived (endDG2 R) ≌ DerivedCategory (ModuleCat (Truncated R 4)) :=
  (MaoLuScalar.endDerivedModel2 R).trans
    (ordinaryDerivedEquivalence (R := R) (S := Truncated R 4))

end
end MaoLuConstantModules
