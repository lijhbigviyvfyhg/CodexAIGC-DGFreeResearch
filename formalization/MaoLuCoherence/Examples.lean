import MaoLuCoherence.TensorComparison

namespace MaoLuCoherence.Examples
open CategoryTheory DGAlgebra
open MaoLuDerivedPairs
open MaoLuDerivedPairs.Examples (A1 A2)
noncomputable section

def freeModel {k : Type} [Field k] (A B : DGAlgebra.Algebra k) : FlatDerivedBimodule (A,B) :=
  (toFlatDerived (A,B)).obj ⟨freeBimodule A B,freeBimodule_kFlat A B⟩

def rational_bicategory : Bicategory (BimoduleAlgebra ℚ) := derivedBicategory
def paper_bicategory (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    Bicategory (BimoduleAlgebra K) := derivedBicategory
def characteristic2_bicategory : Bicategory (BimoduleAlgebra (ZMod 2)) := derivedBicategory

def rational_mixed_pentagon := tensorPentagon (A1 ℚ) (A2 ℚ) (A1 ℚ) (A2 ℚ) (A1 ℚ)
  (freeModel (A1 ℚ) (A2 ℚ)) (freeModel (A2 ℚ) (A1 ℚ))
  (freeModel (A1 ℚ) (A2 ℚ)) (freeModel (A2 ℚ) (A1 ℚ))

def paper_mixed_pentagon (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  tensorPentagon (A1 K) (A2 K) (A1 K) (A2 K) (A1 K)
    (freeModel (A1 K) (A2 K)) (freeModel (A2 K) (A1 K))
    (freeModel (A1 K) (A2 K)) (freeModel (A2 K) (A1 K))

def characteristic2_mixed_pentagon := tensorPentagon
  (A1 (ZMod 2)) (A2 (ZMod 2)) (A1 (ZMod 2)) (A2 (ZMod 2)) (A1 (ZMod 2))
  (freeModel (A1 (ZMod 2)) (A2 (ZMod 2))) (freeModel (A2 (ZMod 2)) (A1 (ZMod 2)))
  (freeModel (A1 (ZMod 2)) (A2 (ZMod 2))) (freeModel (A2 (ZMod 2)) (A1 (ZMod 2)))

def rational_mixed_triangle := tensorTriangle (A1 ℚ) (A2 ℚ) (A1 ℚ)
  (freeModel (A1 ℚ) (A2 ℚ)) (freeModel (A2 ℚ) (A1 ℚ))

def paper_mixed_triangle (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  tensorTriangle (A1 K) (A2 K) (A1 K)
    (freeModel (A1 K) (A2 K)) (freeModel (A2 K) (A1 K))

def characteristic2_mixed_triangle := tensorTriangle (A1 (ZMod 2)) (A2 (ZMod 2)) (A1 (ZMod 2))
  (freeModel (A1 (ZMod 2)) (A2 (ZMod 2))) (freeModel (A2 (ZMod 2)) (A1 (ZMod 2)))

def rational_actual_tensor_comparison := actualTensorComparison (A1 ℚ) (A2 ℚ) (A1 ℚ)
def paper_actual_tensor_comparison (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  actualTensorComparison (A1 K) (A2 K) (A1 K)
def characteristic2_actual_tensor_comparison :=
  actualTensorComparison (A1 (ZMod 2)) (A2 (ZMod 2)) (A1 (ZMod 2))

end
end MaoLuCoherence.Examples
