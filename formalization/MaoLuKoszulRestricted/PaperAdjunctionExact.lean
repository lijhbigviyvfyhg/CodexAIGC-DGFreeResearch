import MaoLuKoszulRestricted.AdjunctionExact
import MaoLuKoszulExact.PaperExact
import MaoLuKoszulRestricted.ContravariantCells
import MaoLuKoszulRestricted.RetractCells
import MaoLuKoszulPerfect.PaperFullFaithful
import MaoLuKoszulAdjunction.PaperGeneratorUnits

namespace MaoLuKoszulRestricted
open CategoryTheory DGAlgebra MaoLuKoszulFunctors MaoLuKoszulAdjunction MaoLuKoszulPerfect
open MaoLuDG MaoLuExt MaoLuInvariants MaoLuDual MaoLuKoszulDual MaoLuKoszulBimodules
open CategoryTheory.Pretriangulated.Opposite
noncomputable section
variable (k : Type) [Field k]

instance paperScalarFunctor_additive (E : Type) [CommRing E] [Algebra k E] :
    (constantOppositeDerived (k := k) (E := E)).functor.Additive :=
  inferInstanceAs ((MaoLuScalar.quasiIsoStrictDerivedEquivalence _ _).functor.Additive)
instance paperScalarInverse_additive (E : Type) [CommRing E] [Algebra k E] :
    (constantOppositeDerived (k := k) (E := E)).inverse.Additive :=
  inferInstanceAs ((MaoLuScalar.quasiIsoStrictDerivedEquivalence _ _).inverse.Additive)
instance paperDoubleOpposite_additive (A : DGAlgebra.Algebra k) :
    (doubleOppositeDerived A).functor.Additive :=
  inferInstanceAs ((MaoLuScalar.quasiIsoStrictDerivedEquivalence _ _).functor.Additive)


instance paperHom1_additive : (koszulHomFunctor1 k).Additive := by
  unfold koszulHomFunctor1
  infer_instance
instance paperReverseHom1_additive : (koszulReverseHomFunctor1 k).Additive := by
  unfold koszulReverseHomFunctor1
  infer_instance

instance paperLeftHom1_additive : (koszulHomFunctor1 k).rightOp.Additive :=
  (koszulDerivedHomAdjunction1 k).left_adjoint_additive
instance paperLeftHom1_commShift : (koszulHomFunctor1 k).rightOp.CommShift ℤ :=
  (koszulDerivedHomAdjunction1 k).leftAdjointCommShift ℤ
instance paperHomAdjunction1_commShift : (koszulDerivedHomAdjunction1 k).CommShift ℤ :=
  (koszulDerivedHomAdjunction1 k).commShift_of_rightAdjoint ℤ
instance paperLeftHom1_triangulated : (koszulHomFunctor1 k).rightOp.IsTriangulated :=
  (koszulDerivedHomAdjunction1 k).isTriangulated_leftAdjoint

def paperCounitProperty1 : ObjectProperty (Derived (constantAlgebra (R := k) (Truncated k 3))) :=
  fun Y => IsIso ((koszulDerivedHomAdjunction1 k).counit.app (Opposite.op Y))

instance paperCounitProperty1_isoClosed : (paperCounitProperty1 k).IsClosedUnderIsomorphisms := by
  change (contravariantPreimage (𝟭 (Derived (constantAlgebra (R := k) (Truncated k 3)))ᵒᵖ)
    (componentIsoProperty (koszulDerivedHomAdjunction1 k).counit)).IsClosedUnderIsomorphisms
  infer_instance
instance paperCounitProperty1_triangulated : (paperCounitProperty1 k).IsTriangulated := by
  change (contravariantPreimage (𝟭 (Derived (constantAlgebra (R := k) (Truncated k 3)))ᵒᵖ)
    (componentIsoProperty (koszulDerivedHomAdjunction1 k).counit)).IsTriangulated
  infer_instance

theorem paperCounit1_retractCells
    (Y : Derived (constantAlgebra (R := k) (Truncated k 3)))
    (hY : retractCells ((toDerived (constantAlgebra (R := k) (Truncated k 3))).obj
      (residueDGModule constant3)) Y) :
    IsIso ((koszulDerivedHomAdjunction1 k).counit.app (Opposite.op Y)) := by
  obtain ⟨Z,hZ,j,r,hjr⟩ := hY
  have hZ' : IsIso ((koszulDerivedHomAdjunction1 k).counit.app (Opposite.op Z)) :=
    hZ (paperCounitProperty1 k) inferInstance inferInstance (koszulDerivedCounitResidue1_isIso k)
  exact componentIso_of_retract (koszulDerivedHomAdjunction1 k).counit r.op j.op
    (by rw [← op_comp,hjr,op_id]) hZ'

instance paperHom2_additive : (koszulHomFunctor2 k).Additive := by
  unfold koszulHomFunctor2
  infer_instance
instance paperReverseHom2_additive : (koszulReverseHomFunctor2 k).Additive := by
  unfold koszulReverseHomFunctor2
  infer_instance

instance paperLeftHom2_additive : (koszulHomFunctor2 k).rightOp.Additive :=
  (koszulDerivedHomAdjunction2 k).left_adjoint_additive
instance paperLeftHom2_commShift : (koszulHomFunctor2 k).rightOp.CommShift ℤ :=
  (koszulDerivedHomAdjunction2 k).leftAdjointCommShift ℤ
instance paperHomAdjunction2_commShift : (koszulDerivedHomAdjunction2 k).CommShift ℤ :=
  (koszulDerivedHomAdjunction2 k).commShift_of_rightAdjoint ℤ
instance paperLeftHom2_triangulated : (koszulHomFunctor2 k).rightOp.IsTriangulated :=
  (koszulDerivedHomAdjunction2 k).isTriangulated_leftAdjoint

def paperCounitProperty2 : ObjectProperty (Derived (constantAlgebra (R := k) (Truncated k 4))) :=
  fun Y => IsIso ((koszulDerivedHomAdjunction2 k).counit.app (Opposite.op Y))

instance paperCounitProperty2_isoClosed : (paperCounitProperty2 k).IsClosedUnderIsomorphisms := by
  change (contravariantPreimage (𝟭 (Derived (constantAlgebra (R := k) (Truncated k 4)))ᵒᵖ)
    (componentIsoProperty (koszulDerivedHomAdjunction2 k).counit)).IsClosedUnderIsomorphisms
  infer_instance
instance paperCounitProperty2_triangulated : (paperCounitProperty2 k).IsTriangulated := by
  change (contravariantPreimage (𝟭 (Derived (constantAlgebra (R := k) (Truncated k 4)))ᵒᵖ)
    (componentIsoProperty (koszulDerivedHomAdjunction2 k).counit)).IsTriangulated
  infer_instance

theorem paperCounit2_retractCells
    (Y : Derived (constantAlgebra (R := k) (Truncated k 4)))
    (hY : retractCells ((toDerived (constantAlgebra (R := k) (Truncated k 4))).obj
      (residueDGModule constant4)) Y) :
    IsIso ((koszulDerivedHomAdjunction2 k).counit.app (Opposite.op Y)) := by
  obtain ⟨Z,hZ,j,r,hjr⟩ := hY
  have hZ' : IsIso ((koszulDerivedHomAdjunction2 k).counit.app (Opposite.op Z)) :=
    hZ (paperCounitProperty2 k) inferInstance inferInstance (koszulDerivedCounitResidue2_isIso k)
  exact componentIso_of_retract (koszulDerivedHomAdjunction2 k).counit r.op j.op
    (by rw [← op_comp,hjr,op_id]) hZ'

end
end MaoLuKoszulRestricted
