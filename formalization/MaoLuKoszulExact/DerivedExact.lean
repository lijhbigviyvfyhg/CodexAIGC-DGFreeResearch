import MaoLuKoszulExact.HomotopyExact
import MaoLuKoszulPerfect.ProjectiveEmbeddingExact

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra MaoLuBimod MaoLuKoszulFunctors MaoLuKoszulAdjunction
open CategoryTheory.Pretriangulated.Opposite
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- The actual projective model uses the triangulated embedding, without putting
an unproved shift structure on the full subcategory of K-projective objects. -/
def fullHomDerivedModel (M : Bimod A B) :
    (Derived A)ᵒᵖ ⥤ Derived (opposite B) :=
  (projectiveDerivedEmbedding A).op ⋙ homOpHomotopyFunctor M ⋙
    homotopyToStrictDerived (opposite B)

instance fullHomDerivedModel_commShift (M : Bimod A B) :
    (fullHomDerivedModel M).CommShift ℤ := by
  unfold fullHomDerivedModel
  infer_instance

instance fullHomDerivedModel_triangulated (M : Bimod A B) :
    (fullHomDerivedModel M).IsTriangulated := by
  unfold fullHomDerivedModel
  infer_instance

def fullHomDerivedComparison (M : Bimod A B) :
    fullHomDerivedModel M ≅ derivedHomOpFunctor M :=
  Iso.refl _

instance derivedHomOpFunctor_commShift (M : Bimod A B) :
    (derivedHomOpFunctor M).CommShift ℤ :=
  Functor.CommShift.ofIso (fullHomDerivedComparison M) ℤ

instance fullHomDerivedComparison_commShift (M : Bimod A B) :
    NatTrans.CommShift (fullHomDerivedComparison M).hom ℤ :=
  Functor.CommShift.ofIso_compatibility (fullHomDerivedComparison M) ℤ

instance derivedHomOpFunctor_triangulated (M : Bimod A B) :
    (derivedHomOpFunctor M).IsTriangulated :=
  Functor.isTriangulated_of_iso (fullHomDerivedComparison M)

end
end MaoLuKoszulExact
