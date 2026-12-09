import MaoLuKoszulCoalgebras.DiagonalTensorFormulas
import MaoLuKoszulCoalgebras.DualMultiplication
import MaoLuKoszulCoalgebras.ReducedCoproducts

namespace MaoLuKoszulCoalgebras.Examples
noncomputable section

def rational_transpose3  :=
  dualTruncatedComul_transpose_multiplication ℚ 3

def rational_transpose4  :=
  dualTruncatedComul_transpose_multiplication ℚ 4

def rational_coaugmentation3  :=
  dualTruncatedCoaugmentation3 ℚ

def rational_coaugmentation4  :=
  dualTruncatedCoaugmentation4 ℚ

def rational_conilpotence3  :=
  reduced3_nilpotent ℚ

def rational_conilpotence4  :=
  reduced4_nilpotent ℚ

def rational_twisting1  :=
  paperTwisting1 ℚ

def rational_twisting2  :=
  paperTwisting2 ℚ

def rational_diagonal1  :=
  coalgebraDiagonalDerivedIso1 ℚ

def rational_diagonal2  :=
  coalgebraDiagonalDerivedIso2 ℚ

def rational_diagonal_augmentation1  :=
  coalgebraDiagonalBimoduleAugmentation1_quasiIso ℚ

def rational_diagonal_augmentation2  :=
  coalgebraDiagonalBimoduleAugmentation2_quasiIso ℚ

def paper_transpose3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  dualTruncatedComul_transpose_multiplication K 3

def paper_transpose4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  dualTruncatedComul_transpose_multiplication K 4

def paper_coaugmentation3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  dualTruncatedCoaugmentation3 K

def paper_coaugmentation4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  dualTruncatedCoaugmentation4 K

def paper_conilpotence3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  reduced3_nilpotent K

def paper_conilpotence4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  reduced4_nilpotent K

def paper_twisting1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  paperTwisting1 K

def paper_twisting2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  paperTwisting2 K

def paper_diagonal1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  coalgebraDiagonalDerivedIso1 K

def paper_diagonal2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  coalgebraDiagonalDerivedIso2 K

def paper_diagonal_augmentation1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  coalgebraDiagonalBimoduleAugmentation1_quasiIso K

def paper_diagonal_augmentation2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  coalgebraDiagonalBimoduleAugmentation2_quasiIso K

def characteristic2_transpose3  :=
  dualTruncatedComul_transpose_multiplication (ZMod 2) 3

def characteristic2_transpose4  :=
  dualTruncatedComul_transpose_multiplication (ZMod 2) 4

def characteristic2_coaugmentation3  :=
  dualTruncatedCoaugmentation3 (ZMod 2)

def characteristic2_coaugmentation4  :=
  dualTruncatedCoaugmentation4 (ZMod 2)

def characteristic2_conilpotence3  :=
  reduced3_nilpotent (ZMod 2)

def characteristic2_conilpotence4  :=
  reduced4_nilpotent (ZMod 2)

def characteristic2_twisting1  :=
  paperTwisting1 (ZMod 2)

def characteristic2_twisting2  :=
  paperTwisting2 (ZMod 2)

def characteristic2_diagonal1  :=
  coalgebraDiagonalDerivedIso1 (ZMod 2)

def characteristic2_diagonal2  :=
  coalgebraDiagonalDerivedIso2 (ZMod 2)

def characteristic2_diagonal_augmentation1  :=
  coalgebraDiagonalBimoduleAugmentation1_quasiIso (ZMod 2)

def characteristic2_diagonal_augmentation2  :=
  coalgebraDiagonalBimoduleAugmentation2_quasiIso (ZMod 2)

end
end MaoLuKoszulCoalgebras.Examples
