import MaoLuKoszulExact.DerivedExact
import MaoLuKoszulExact.ScalarEquivalenceExact
import MaoLuKoszulExact.DerivedUnitProperty
import MaoLuKoszulPerfect.IsoComponents
import MaoLuScalarSupport.ModuleRestrictionTriangulated

namespace MaoLuKoszulRestricted
open CategoryTheory DGAlgebra MaoLuBimod MaoLuKoszulFunctors MaoLuKoszulAdjunction
open MaoLuKoszulExact MaoLuKoszulPerfect
open CategoryTheory.Pretriangulated.Opposite
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

instance homotopyHom_additive (M : Bimod A B) : (homOpHomotopyFunctor M).Additive :=
  Functor.additive_of_iso (fullHomHomotopyComparison M)

instance fullHomDerivedModel_additive (M : Bimod A B) : (fullHomDerivedModel M).Additive := by
  unfold fullHomDerivedModel
  infer_instance

instance actualDerivedHom_additive (M : Bimod A B) : (derivedHomOpFunctor M).Additive :=
  Functor.additive_of_iso (fullHomDerivedComparison M)

instance scalarEquivalence_functor_additive (f : A ⟶ B) (hf : QuasiIso f.hom) :
    (MaoLuScalar.quasiIsoStrictDerivedEquivalence f hf).functor.Additive :=
  Functor.additive_of_iso (MaoLuScalar.quasiIsoRestrictionFunctorIso f hf).symm

instance scalarEquivalence_inverse_additive (f : A ⟶ B) (hf : QuasiIso f.hom) :
    (MaoLuScalar.quasiIsoStrictDerivedEquivalence f hf).inverse.Additive :=
  (MaoLuScalar.quasiIsoStrictDerivedEquivalence f hf).toAdjunction.right_adjoint_additive

instance reverseHomotopy_additive (M : Bimod A B) : (reverseHomotopyFunctor M).Additive := by
  unfold reverseHomotopyFunctor
  infer_instance
instance reverseHomotopy_commShift (M : Bimod A B) : (reverseHomotopyFunctor M).CommShift ℤ := by
  unfold reverseHomotopyFunctor
  infer_instance
instance reverseHomotopy_triangulated (M : Bimod A B) : (reverseHomotopyFunctor M).IsTriangulated := by
  unfold reverseHomotopyFunctor
  infer_instance

instance hybridReverse_additive (M : Bimod A B) : (derivedReverseHomFunctor M).Additive := by
  unfold derivedReverseHomFunctor
  infer_instance
instance hybridReverse_commShift (M : Bimod A B) : (derivedReverseHomFunctor M).CommShift ℤ := by
  unfold derivedReverseHomFunctor
  infer_instance
instance hybridReverse_triangulated (M : Bimod A B) : (derivedReverseHomFunctor M).IsTriangulated := by
  unfold derivedReverseHomFunctor
  infer_instance

instance actualLeftHom_additive (M : Bimod A B) : (derivedHomOpFunctor M).rightOp.Additive :=
  (derivedHomAdjunction M).left_adjoint_additive
instance actualLeftHom_commShift (M : Bimod A B) : (derivedHomOpFunctor M).rightOp.CommShift ℤ :=
  (derivedHomAdjunction M).leftAdjointCommShift ℤ
instance actualHomAdjunction_commShift (M : Bimod A B) : (derivedHomAdjunction M).CommShift ℤ :=
  (derivedHomAdjunction M).commShift_of_rightAdjoint ℤ
instance actualLeftHom_triangulated (M : Bimod A B) : (derivedHomOpFunctor M).rightOp.IsTriangulated :=
  (derivedHomAdjunction M).isTriangulated_leftAdjoint

instance derivedUnit_all_triangulated (M : Bimod A B) :
    (derivedUnitIsoProperty M).IsTriangulated := by
  change (componentIsoProperty (derivedHomAdjunction M).unit).IsTriangulated
  infer_instance

def hybridCounitProperty (M : Bimod A B) : ObjectProperty (Derived (opposite B))ᵒᵖ :=
  componentIsoProperty (derivedHomAdjunction M).counit
instance hybridCounit_triangulated (M : Bimod A B) :
    (hybridCounitProperty M).IsTriangulated := by
  unfold hybridCounitProperty
  infer_instance

end
end MaoLuKoszulRestricted
