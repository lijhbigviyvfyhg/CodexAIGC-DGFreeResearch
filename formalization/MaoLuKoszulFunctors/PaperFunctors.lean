import MaoLuKoszulFunctors.DerivedFunctor
import MaoLuKoszulFunctors.OppositeBimodule
import MaoLuDoubleCentralizer.DoubleCentralizerTransport
import MaoLuRightActions.ConstantOpposite

namespace MaoLuKoszulFunctors
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod
open MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuKoszulBimodules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]

def constantOppositeDerived :
    Derived (opposite (constantAlgebra (R := k) E)) ≌ Derived (constantAlgebra (R := k) E) :=
  MaoLuScalar.quasiIsoStrictDerivedEquivalence
    (MaoLuRightActions.constantOppositeIso (R := k) (S := E)).inv (by infer_instance)

def doubleOppositeDerived (A : DGAlgebra.Algebra k) :
    Derived (opposite (opposite A)) ≌ Derived A :=
  MaoLuScalar.quasiIsoStrictDerivedEquivalence (oppositeInvolution A).inv (by infer_instance)

/-- The original Koszul bimodule defines a contravariant derived Hom functor
into the actual truncated Ext algebra, with its full action. -/
def koszulHomFunctor1 (k : Type) [Field k] :
    (Derived (dgAlgebra (data1 k)))ᵒᵖ ⥤
      Derived (constantAlgebra (R := k) (Truncated k 3)) :=
  derivedHomOpFunctor (koszulBimodule1 k) ⋙
    (constantOppositeDerived (k := k) (E := Truncated k 3)).functor

def koszulHomFunctor2 (k : Type) [Field k] :
    (Derived (dgAlgebra (data2 k)))ᵒᵖ ⥤
      Derived (constantAlgebra (R := k) (Truncated k 4)) :=
  derivedHomOpFunctor (koszulBimodule2 k) ⋙
    (constantOppositeDerived (k := k) (E := Truncated k 4)).functor

def koszulReverseHomFunctor1 (k : Type) [Field k] :
    (Derived (constantAlgebra (R := k) (Truncated k 3)))ᵒᵖ ⥤
      Derived (dgAlgebra (data1 k)) :=
  (constantOppositeDerived (k := k) (E := Truncated k 3)).inverse.op ⋙
    derivedHomOpFunctor (oppositeBimodule (koszulBimodule1 k)) ⋙
      (doubleOppositeDerived (dgAlgebra (data1 k))).functor

def koszulReverseHomFunctor2 (k : Type) [Field k] :
    (Derived (constantAlgebra (R := k) (Truncated k 4)))ᵒᵖ ⥤
      Derived (dgAlgebra (data2 k)) :=
  (constantOppositeDerived (k := k) (E := Truncated k 4)).inverse.op ⋙
    derivedHomOpFunctor (oppositeBimodule (koszulBimodule2 k)) ⋙
      (doubleOppositeDerived (dgAlgebra (data2 k))).functor

def koszulHomFunctor1Factors (k : Type) [Field k] :
    (kProjectiveStrictDerivedEquivalenceAll (dgAlgebra (data1 k))).functor.op ⋙
        koszulHomFunctor1 k ≅
      kProjectiveHomOpFunctor (koszulBimodule1 k) ⋙
        (constantOppositeDerived (k := k) (E := Truncated k 3)).functor :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedHomOpFunctorFactors (koszulBimodule1 k)) _

def koszulHomFunctor2Factors (k : Type) [Field k] :
    (kProjectiveStrictDerivedEquivalenceAll (dgAlgebra (data2 k))).functor.op ⋙
        koszulHomFunctor2 k ≅
      kProjectiveHomOpFunctor (koszulBimodule2 k) ⋙
        (constantOppositeDerived (k := k) (E := Truncated k 4)).functor :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedHomOpFunctorFactors (koszulBimodule2 k)) _

end
end MaoLuKoszulFunctors
