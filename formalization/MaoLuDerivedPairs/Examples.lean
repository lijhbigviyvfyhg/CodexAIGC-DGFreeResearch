import MaoLuDerivedPairs.FreeModels

namespace MaoLuDerivedPairs.Examples
open DGAlgebra MaoLuExt MaoLuDG
noncomputable section

abbrev A1 (k : Type) [Field k] := dgAlgebra (data1 k)
abbrev A2 (k : Type) [Field k] := dgAlgebra (data2 k)

def rational_pair_comparison := flatBimoduleDerivedEquivalence (k:=ℚ) (A1 ℚ,A2 ℚ)
def rational_reverse_pair := flatBimoduleDerivedEquivalence (k:=ℚ) (A2 ℚ,A1 ℚ)
def paper_pair_comparison (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  flatBimoduleDerivedEquivalence (k:=K) (A1 K,A2 K)
def characteristic2_pair_comparison := flatBimoduleDerivedEquivalence (k:=ZMod 2) (A1 (ZMod 2),A2 (ZMod 2))

def rational_free_tensor121 := freeTensorModelIso (k:=ℚ) (A1 ℚ) (A2 ℚ) (A1 ℚ)
def rational_free_tensor212 := freeTensorModelIso (k:=ℚ) (A2 ℚ) (A1 ℚ) (A2 ℚ)
def paper_free_tensor121 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  freeTensorModelIso (k:=K) (A1 K) (A2 K) (A1 K)
def paper_free_tensor212 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  freeTensorModelIso (k:=K) (A2 K) (A1 K) (A2 K)
def characteristic2_free_tensor121 := freeTensorModelIso (k:=ZMod 2) (A1 (ZMod 2)) (A2 (ZMod 2)) (A1 (ZMod 2))
def characteristic2_free_tensor212 := freeTensorModelIso (k:=ZMod 2) (A2 (ZMod 2)) (A1 (ZMod 2)) (A2 (ZMod 2))

def rational_resolution_tensor121 := freeTensorResolutionIso (k:=ℚ) (A1 ℚ) (A2 ℚ) (A1 ℚ)
def rational_resolution_tensor212 := freeTensorResolutionIso (k:=ℚ) (A2 ℚ) (A1 ℚ) (A2 ℚ)
def paper_resolution_tensor121 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  freeTensorResolutionIso (k:=K) (A1 K) (A2 K) (A1 K)
def paper_resolution_tensor212 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  freeTensorResolutionIso (k:=K) (A2 K) (A1 K) (A2 K)

end
end MaoLuDerivedPairs.Examples
