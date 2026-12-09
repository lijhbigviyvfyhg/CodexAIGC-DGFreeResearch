import MaoLuKoszulAdjunction.ProjectiveUnitMaps
import DGAlgebra.DerivedTriangulated
import Mathlib.CategoryTheory.Triangulated.Adjunction

namespace MaoLuKoszulPerfect
open CategoryTheory DGAlgebra MaoLuKoszulFunctors MaoLuKoszulAdjunction
noncomputable section
universe u
variable {R : Type u} [CommRing R] (A : DGAlgebra.Algebra R)

instance homotopyToStrictDerived_additive : (homotopyToStrictDerived A).Additive :=
  inferInstanceAs (homotopyToDerived A ⋙ (derivedEquivalence A).inverse).Additive

instance homotopyToStrictDerived_commShift : (homotopyToStrictDerived A).CommShift ℤ :=
  inferInstanceAs ((homotopyToDerived A ⋙ (derivedEquivalence A).inverse).CommShift ℤ)

instance homotopyToStrictDerived_triangulated : (homotopyToStrictDerived A).IsTriangulated :=
  inferInstanceAs (homotopyToDerived A ⋙ (derivedEquivalence A).inverse).IsTriangulated

instance projectiveDerivedEmbedding_additive : (projectiveDerivedEmbedding A).Additive :=
  (projectiveEmbeddingAdjunction A).left_adjoint_additive

instance projectiveDerivedEmbedding_commShift : (projectiveDerivedEmbedding A).CommShift ℤ :=
  (projectiveEmbeddingAdjunction A).leftAdjointCommShift ℤ

instance projectiveEmbeddingAdjunction_commShift : (projectiveEmbeddingAdjunction A).CommShift ℤ :=
  (projectiveEmbeddingAdjunction A).commShift_of_rightAdjoint ℤ

instance projectiveDerivedEmbedding_triangulated : (projectiveDerivedEmbedding A).IsTriangulated :=
  (projectiveEmbeddingAdjunction A).isTriangulated_leftAdjoint

end
end MaoLuKoszulPerfect
