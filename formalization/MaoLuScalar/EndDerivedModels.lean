import MaoLuScalar.NativeInductionBridge

namespace MaoLuScalar
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
noncomputable section

def endDerivedModel1 (R : Type) [CommRing R] [Nontrivial R] :
    Derived (endDG1 R) ≌ Derived (constantAlgebra (R:=R) (Truncated R 3)) :=
  quasiIsoStrictDerivedEquivalence (koszulDualFormality1 R) (koszulDualFormality1_quasiIso R)

def endDerivedModel2 (R : Type) [CommRing R] [Nontrivial R] :
    Derived (endDG2 R) ≌ Derived (constantAlgebra (R:=R) (Truncated R 4)) :=
  quasiIsoStrictDerivedEquivalence (koszulDualFormality2 R) (koszulDualFormality2_quasiIso R)

theorem endRestriction1_isEquivalence (R : Type) [CommRing R] [Nontrivial R] :
    (derivedRestrictScalars (koszulDualFormality1 R)).IsEquivalence :=
  derivedRestriction_isEquivalence _ (koszulDualFormality1_quasiIso R)

theorem endRestriction2_isEquivalence (R : Type) [CommRing R] [Nontrivial R] :
    (derivedRestrictScalars (koszulDualFormality2 R)).IsEquivalence :=
  derivedRestriction_isEquivalence _ (koszulDualFormality2_quasiIso R)

theorem endRestriction1_isTriangulated (R : Type) [CommRing R] [Nontrivial R] :
    (derivedRestrictScalars (koszulDualFormality1 R)).IsTriangulated :=
  derivedRestriction_isTriangulated _

theorem endRestriction2_isTriangulated (R : Type) [CommRing R] [Nontrivial R] :
    (derivedRestrictScalars (koszulDualFormality2 R)).IsTriangulated :=
  derivedRestriction_isTriangulated _

end
end MaoLuScalar
