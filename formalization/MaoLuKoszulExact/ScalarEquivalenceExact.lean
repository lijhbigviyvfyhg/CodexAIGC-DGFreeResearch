import MaoLuScalar.NativeInductionBridge
import Mathlib.CategoryTheory.Triangulated.Adjunction

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra MaoLuScalar
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

instance quasiIsoStrictDerivedEquivalence_functor_commShift (f : A ⟶ B)
    (hf : QuasiIso f.hom) :
    (quasiIsoStrictDerivedEquivalence f hf).functor.CommShift ℤ :=
  Functor.CommShift.ofIso (quasiIsoRestrictionFunctorIso f hf).symm ℤ

instance quasiIsoRestrictionFunctorIso_inv_commShift (f : A ⟶ B)
    (hf : QuasiIso f.hom) :
    NatTrans.CommShift (quasiIsoRestrictionFunctorIso f hf).inv ℤ :=
  Functor.CommShift.ofIso_compatibility (quasiIsoRestrictionFunctorIso f hf).symm ℤ

instance quasiIsoStrictDerivedEquivalence_functor_triangulated (f : A ⟶ B)
    (hf : QuasiIso f.hom) :
    (quasiIsoStrictDerivedEquivalence f hf).functor.IsTriangulated := by
  letI : NatTrans.CommShift (quasiIsoRestrictionFunctorIso f hf).symm.hom ℤ :=
    quasiIsoRestrictionFunctorIso_inv_commShift f hf
  exact Functor.isTriangulated_of_iso (quasiIsoRestrictionFunctorIso f hf).symm

instance quasiIsoStrictDerivedEquivalence_inverse_commShift (f : A ⟶ B)
    (hf : QuasiIso f.hom) :
    (quasiIsoStrictDerivedEquivalence f hf).inverse.CommShift ℤ :=
  (quasiIsoStrictDerivedEquivalence f hf).toAdjunction.rightAdjointCommShift ℤ

instance quasiIsoStrictDerivedEquivalence_adjunction_commShift (f : A ⟶ B)
    (hf : QuasiIso f.hom) :
    (quasiIsoStrictDerivedEquivalence f hf).toAdjunction.CommShift ℤ :=
  (quasiIsoStrictDerivedEquivalence f hf).toAdjunction.commShift_of_leftAdjoint ℤ

instance quasiIsoStrictDerivedEquivalence_inverse_triangulated (f : A ⟶ B)
    (hf : QuasiIso f.hom) :
    (quasiIsoStrictDerivedEquivalence f hf).inverse.IsTriangulated :=
  (quasiIsoStrictDerivedEquivalence f hf).toAdjunction.isTriangulated_rightAdjoint

end
end MaoLuKoszulExact
