import MaoLuFiniteCohomology.PaperFiniteDuality
namespace MaoLuFiniteCohomology.Examples
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt
noncomputable section
def rational_finiteCohomologyEquality1  :=
  originalFiniteCohomology_eq_cells1 ℚ

def rational_finiteCohomologyDuality1  :=
  koszulFiniteCohomologyPerfectEquivalence1 ℚ

def rational_forward1  :=
  koszulFiniteCohomologyFunctorComparison1 ℚ

def rational_inverse1  :=
  koszulFiniteCohomologyInverseComparison1 ℚ

def rational_finiteGeneration1 (X : Derived (dgAlgebra (data1 ℚ))) (hX : finiteCohomology (dgAlgebra (data1 ℚ)) X)  :=
  original_finiteCohomology_finiteCell X hX

def rational_boundedModel1 (X : Derived (dgAlgebra (data1 ℚ))) (hX : finiteCohomology (dgAlgebra (data1 ℚ)) X)  :=
  original_finiteCohomology_bounded_model X hX

def rational_canonicalUnit1 (X : Derived (dgAlgebra (data1 ℚ))) (hX : finiteCohomology (dgAlgebra (data1 ℚ)) X)  :=
  koszulCanonicalUnitFiniteCohomology1_isIso ℚ X hX

def rational_finiteCohomologyTriangles1  :=
  finiteCohomology_triangulated (dgAlgebra (data1 ℚ))

def rational_finiteCohomologyEquality2  :=
  originalFiniteCohomology_eq_cells2 ℚ

def rational_finiteCohomologyDuality2  :=
  koszulFiniteCohomologyPerfectEquivalence2 ℚ

def rational_forward2  :=
  koszulFiniteCohomologyFunctorComparison2 ℚ

def rational_inverse2  :=
  koszulFiniteCohomologyInverseComparison2 ℚ

def rational_finiteGeneration2 (X : Derived (dgAlgebra (data2 ℚ))) (hX : finiteCohomology (dgAlgebra (data2 ℚ)) X)  :=
  original_finiteCohomology_finiteCell X hX

def rational_boundedModel2 (X : Derived (dgAlgebra (data2 ℚ))) (hX : finiteCohomology (dgAlgebra (data2 ℚ)) X)  :=
  original_finiteCohomology_bounded_model X hX

def rational_canonicalUnit2 (X : Derived (dgAlgebra (data2 ℚ))) (hX : finiteCohomology (dgAlgebra (data2 ℚ)) X)  :=
  koszulCanonicalUnitFiniteCohomology2_isIso ℚ X hX

def rational_finiteCohomologyTriangles2  :=
  finiteCohomology_triangulated (dgAlgebra (data2 ℚ))

def paper_finiteCohomologyEquality1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalFiniteCohomology_eq_cells1 K

def paper_finiteCohomologyDuality1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulFiniteCohomologyPerfectEquivalence1 K

def paper_forward1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulFiniteCohomologyFunctorComparison1 K

def paper_inverse1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulFiniteCohomologyInverseComparison1 K

def paper_finiteGeneration1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data1 K))) (hX : finiteCohomology (dgAlgebra (data1 K)) X)  :=
  original_finiteCohomology_finiteCell X hX

def paper_boundedModel1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data1 K))) (hX : finiteCohomology (dgAlgebra (data1 K)) X)  :=
  original_finiteCohomology_bounded_model X hX

def paper_canonicalUnit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data1 K))) (hX : finiteCohomology (dgAlgebra (data1 K)) X)  :=
  koszulCanonicalUnitFiniteCohomology1_isIso K X hX

def paper_finiteCohomologyTriangles1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  finiteCohomology_triangulated (dgAlgebra (data1 K))

def paper_finiteCohomologyEquality2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalFiniteCohomology_eq_cells2 K

def paper_finiteCohomologyDuality2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulFiniteCohomologyPerfectEquivalence2 K

def paper_forward2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulFiniteCohomologyFunctorComparison2 K

def paper_inverse2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulFiniteCohomologyInverseComparison2 K

def paper_finiteGeneration2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data2 K))) (hX : finiteCohomology (dgAlgebra (data2 K)) X)  :=
  original_finiteCohomology_finiteCell X hX

def paper_boundedModel2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data2 K))) (hX : finiteCohomology (dgAlgebra (data2 K)) X)  :=
  original_finiteCohomology_bounded_model X hX

def paper_canonicalUnit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data2 K))) (hX : finiteCohomology (dgAlgebra (data2 K)) X)  :=
  koszulCanonicalUnitFiniteCohomology2_isIso K X hX

def paper_finiteCohomologyTriangles2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  finiteCohomology_triangulated (dgAlgebra (data2 K))

def characteristic2_finiteCohomologyEquality1  :=
  originalFiniteCohomology_eq_cells1 (ZMod 2)

def characteristic2_finiteCohomologyDuality1  :=
  koszulFiniteCohomologyPerfectEquivalence1 (ZMod 2)

def characteristic2_forward1  :=
  koszulFiniteCohomologyFunctorComparison1 (ZMod 2)

def characteristic2_inverse1  :=
  koszulFiniteCohomologyInverseComparison1 (ZMod 2)

def characteristic2_finiteGeneration1 (X : Derived (dgAlgebra (data1 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data1 (ZMod 2))) X)  :=
  original_finiteCohomology_finiteCell X hX

def characteristic2_boundedModel1 (X : Derived (dgAlgebra (data1 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data1 (ZMod 2))) X)  :=
  original_finiteCohomology_bounded_model X hX

def characteristic2_canonicalUnit1 (X : Derived (dgAlgebra (data1 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data1 (ZMod 2))) X)  :=
  koszulCanonicalUnitFiniteCohomology1_isIso (ZMod 2) X hX

def characteristic2_finiteCohomologyTriangles1  :=
  finiteCohomology_triangulated (dgAlgebra (data1 (ZMod 2)))

def characteristic2_finiteCohomologyEquality2  :=
  originalFiniteCohomology_eq_cells2 (ZMod 2)

def characteristic2_finiteCohomologyDuality2  :=
  koszulFiniteCohomologyPerfectEquivalence2 (ZMod 2)

def characteristic2_forward2  :=
  koszulFiniteCohomologyFunctorComparison2 (ZMod 2)

def characteristic2_inverse2  :=
  koszulFiniteCohomologyInverseComparison2 (ZMod 2)

def characteristic2_finiteGeneration2 (X : Derived (dgAlgebra (data2 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data2 (ZMod 2))) X)  :=
  original_finiteCohomology_finiteCell X hX

def characteristic2_boundedModel2 (X : Derived (dgAlgebra (data2 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data2 (ZMod 2))) X)  :=
  original_finiteCohomology_bounded_model X hX

def characteristic2_canonicalUnit2 (X : Derived (dgAlgebra (data2 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data2 (ZMod 2))) X)  :=
  koszulCanonicalUnitFiniteCohomology2_isIso (ZMod 2) X hX

def characteristic2_finiteCohomologyTriangles2  :=
  finiteCohomology_triangulated (dgAlgebra (data2 (ZMod 2)))

end
end MaoLuFiniteCohomology.Examples
