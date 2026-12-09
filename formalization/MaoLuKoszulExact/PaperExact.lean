import MaoLuKoszulExact.DerivedExact
import MaoLuKoszulExact.ScalarEquivalenceExact
import MaoLuKoszulFunctors.PaperFunctors
import MaoLuKoszulBidual.ReverseImages

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra MaoLuBimod MaoLuKoszulFunctors MaoLuKoszulBidual
open CategoryTheory.Pretriangulated.Opposite
noncomputable section
variable (k : Type) [CommRing k]

instance constantOppositeDerived_functor_commShift (E : Type) [CommRing E] [Algebra k E] :
    (constantOppositeDerived (k := k) (E := E)).functor.CommShift ℤ :=
  inferInstanceAs ((MaoLuScalar.quasiIsoStrictDerivedEquivalence _ _).functor.CommShift ℤ)
instance constantOppositeDerived_functor_triangulated (E : Type) [CommRing E] [Algebra k E] :
    (constantOppositeDerived (k := k) (E := E)).functor.IsTriangulated :=
  inferInstanceAs ((MaoLuScalar.quasiIsoStrictDerivedEquivalence _ _).functor.IsTriangulated)
instance constantOppositeDerived_inverse_commShift (E : Type) [CommRing E] [Algebra k E] :
    (constantOppositeDerived (k := k) (E := E)).inverse.CommShift ℤ :=
  inferInstanceAs ((MaoLuScalar.quasiIsoStrictDerivedEquivalence _ _).inverse.CommShift ℤ)
instance constantOppositeDerived_inverse_triangulated (E : Type) [CommRing E] [Algebra k E] :
    (constantOppositeDerived (k := k) (E := E)).inverse.IsTriangulated :=
  inferInstanceAs ((MaoLuScalar.quasiIsoStrictDerivedEquivalence _ _).inverse.IsTriangulated)

instance doubleOppositeDerived_functor_commShift (A : DGAlgebra.Algebra k) :
    (doubleOppositeDerived A).functor.CommShift ℤ :=
  inferInstanceAs ((MaoLuScalar.quasiIsoStrictDerivedEquivalence _ _).functor.CommShift ℤ)
instance doubleOppositeDerived_functor_triangulated (A : DGAlgebra.Algebra k) :
    (doubleOppositeDerived A).functor.IsTriangulated :=
  inferInstanceAs ((MaoLuScalar.quasiIsoStrictDerivedEquivalence _ _).functor.IsTriangulated)

instance reverseHomOpFunctor_commShift {A B : DGAlgebra.Algebra k} (M : Bimod A B) :
    (reverseHomOpFunctor M).CommShift ℤ := by
  unfold reverseHomOpFunctor
  infer_instance
instance reverseHomOpFunctor_triangulated {A B : DGAlgebra.Algebra k} (M : Bimod A B) :
    (reverseHomOpFunctor M).IsTriangulated := by
  unfold reverseHomOpFunctor
  infer_instance

variable (K : Type) [Field K]
instance koszulHomFunctor1_commShift : (koszulHomFunctor1 K).CommShift ℤ := by
  unfold koszulHomFunctor1
  infer_instance
instance koszulHomFunctor2_commShift : (koszulHomFunctor2 K).CommShift ℤ := by
  unfold koszulHomFunctor2
  infer_instance
instance koszulHomFunctor1_triangulated : (koszulHomFunctor1 K).IsTriangulated := by
  unfold koszulHomFunctor1
  infer_instance
instance koszulHomFunctor2_triangulated : (koszulHomFunctor2 K).IsTriangulated := by
  unfold koszulHomFunctor2
  infer_instance
instance koszulReverseHomFunctor1_commShift : (koszulReverseHomFunctor1 K).CommShift ℤ := by
  unfold koszulReverseHomFunctor1
  infer_instance
instance koszulReverseHomFunctor2_commShift : (koszulReverseHomFunctor2 K).CommShift ℤ := by
  unfold koszulReverseHomFunctor2
  infer_instance
instance koszulReverseHomFunctor1_triangulated : (koszulReverseHomFunctor1 K).IsTriangulated := by
  unfold koszulReverseHomFunctor1
  infer_instance
instance koszulReverseHomFunctor2_triangulated : (koszulReverseHomFunctor2 K).IsTriangulated := by
  unfold koszulReverseHomFunctor2
  infer_instance

end
end MaoLuKoszulExact
