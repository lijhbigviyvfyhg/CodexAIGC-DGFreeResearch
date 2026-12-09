import MaoLuDPicTwists.MatrixTwists

namespace MaoLuDPicTwists.Examples
open CategoryTheory DGAlgebra MaoLu41
open MaoLuDerivedPairs.Examples (A1 A2)
noncomputable section

def rational_matrix1 := matrixTwist1 ℚ
def rational_matrix2 := matrixTwist2 ℚ
def paper_matrix1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := matrixTwist1 K
def paper_matrix2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := matrixTwist2 K
def characteristic2_matrix1 := matrixTwist1 (ZMod 2)
def characteristic2_matrix2 := matrixTwist2 (ZMod 2)

def rational_end_matrix1 := endMatrixTwist1 ℚ
def rational_end_matrix2 := endMatrixTwist2 ℚ
def paper_end_matrix1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := endMatrixTwist1 K
def paper_end_matrix2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := endMatrixTwist2 K
def characteristic2_end_matrix1 := endMatrixTwist1 (ZMod 2)
def characteristic2_end_matrix2 := endMatrixTwist2 (ZMod 2)

def rational_original_aut1 := dgAutPicard (A1 ℚ)
def rational_original_aut2 := dgAutPicard (A2 ℚ)
def paper_original_aut1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := dgAutPicard (A1 K)
def paper_original_aut2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := dgAutPicard (A2 K)
def characteristic2_original_aut1 := dgAutPicard (A1 (ZMod 2))
def characteristic2_original_aut2 := dgAutPicard (A2 (ZMod 2))

def rational_parameter_twist1 := matrixTwist1 ℚ (u1 1)
def rational_parameter_twist2 := matrixTwist2 ℚ (u2 1 1)
def rational_end_parameter1 := endMatrixTwist1 ℚ (u1 1)
def rational_end_parameter2 := endMatrixTwist2 ℚ (u2 1 1)

end
end MaoLuDPicTwists.Examples
