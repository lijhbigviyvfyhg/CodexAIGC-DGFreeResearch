import MaoLuPicardTransport.Identity

namespace MaoLuPicardTransport.Examples
open CategoryTheory DGAlgebra
open MaoLuDerivedPairs.Examples (A1 A2)
noncomputable section

def rational_model_comparison1 := modelPicardToActual (A1 ℚ)
def rational_model_comparison2 := modelPicardToActual (A2 ℚ)
def paper_model_comparison1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := modelPicardToActual (A1 K)
def paper_model_comparison2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := modelPicardToActual (A2 K)
def characteristic2_model_comparison1 := modelPicardToActual (A1 (ZMod 2))
def characteristic2_model_comparison2 := modelPicardToActual (A2 (ZMod 2))

def rational_actual_identity1 := actualSelfMorita_apply (A1 ℚ)
def rational_actual_identity2 := actualSelfMorita_apply (A2 ℚ)
def paper_actual_identity1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := actualSelfMorita_apply (A1 K)
def paper_actual_identity2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := actualSelfMorita_apply (A2 K)
def characteristic2_actual_identity1 := actualSelfMorita_apply (A1 (ZMod 2))
def characteristic2_actual_identity2 := actualSelfMorita_apply (A2 (ZMod 2))

end
end MaoLuPicardTransport.Examples
