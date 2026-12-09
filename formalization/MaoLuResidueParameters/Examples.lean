import MaoLuResidueParameters.ActualParameters
namespace MaoLuResidueParameters.Examples
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuTiltingAction MaoLuResidueOrbits
noncomputable section
def rational_residueAlgebra1  :=
  originalResidueEndAlgEquiv1 ℚ

def rational_ringComparison1  :=
  originalResidueEndAlgEquiv1_toRingEquiv ℚ

def rational_endAut1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicResidueEndAlgAut1 ℚ x

def rational_extAut1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicExtAlgAut1 ℚ x

def rational_matrix1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicMatrixParameter1 ℚ x

def rational_matrixSpec1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicMatrixParameter1_spec ℚ x

def rational_parameter1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicParameter1 ℚ x

def rational_choiceIndependent1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ))) (e : (dpicModuleEquivalence (dgAlgebra (data1 ℚ)) x).functor.obj ((toDerived (dgAlgebra (data1 ℚ))).obj (trivialModule (data1 ℚ))) ≅ ((toDerived (dgAlgebra (data1 ℚ))).obj (trivialModule (data1 ℚ)))⟦dpicResidueShiftIndex1 ℚ x⟧)  :=
  originalDPicResidueEndAlgAut1_eq_of_iso ℚ x e

def rational_residueAlgebra2  :=
  originalResidueEndAlgEquiv2 ℚ

def rational_ringComparison2  :=
  originalResidueEndAlgEquiv2_toRingEquiv ℚ

def rational_endAut2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicResidueEndAlgAut2 ℚ x

def rational_extAut2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicExtAlgAut2 ℚ x

def rational_matrix2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicMatrixParameter2 ℚ x

def rational_matrixSpec2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicMatrixParameter2_spec ℚ x

def rational_parameter2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicParameter2 ℚ x

def rational_choiceIndependent2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ))) (e : (dpicModuleEquivalence (dgAlgebra (data2 ℚ)) x).functor.obj ((toDerived (dgAlgebra (data2 ℚ))).obj (trivialModule (data2 ℚ))) ≅ ((toDerived (dgAlgebra (data2 ℚ))).obj (trivialModule (data2 ℚ)))⟦dpicResidueShiftIndex2 ℚ x⟧)  :=
  originalDPicResidueEndAlgAut2_eq_of_iso ℚ x e

def paper_residueAlgebra1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalResidueEndAlgEquiv1 K

def paper_ringComparison1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalResidueEndAlgEquiv1_toRingEquiv K

def paper_endAut1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicResidueEndAlgAut1 K x

def paper_extAut1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicExtAlgAut1 K x

def paper_matrix1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicMatrixParameter1 K x

def paper_matrixSpec1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicMatrixParameter1_spec K x

def paper_parameter1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicParameter1 K x

def paper_choiceIndependent1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K))) (e : (dpicModuleEquivalence (dgAlgebra (data1 K)) x).functor.obj ((toDerived (dgAlgebra (data1 K))).obj (trivialModule (data1 K))) ≅ ((toDerived (dgAlgebra (data1 K))).obj (trivialModule (data1 K)))⟦dpicResidueShiftIndex1 K x⟧)  :=
  originalDPicResidueEndAlgAut1_eq_of_iso K x e

def paper_residueAlgebra2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalResidueEndAlgEquiv2 K

def paper_ringComparison2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalResidueEndAlgEquiv2_toRingEquiv K

def paper_endAut2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicResidueEndAlgAut2 K x

def paper_extAut2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicExtAlgAut2 K x

def paper_matrix2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicMatrixParameter2 K x

def paper_matrixSpec2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicMatrixParameter2_spec K x

def paper_parameter2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicParameter2 K x

def paper_choiceIndependent2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K))) (e : (dpicModuleEquivalence (dgAlgebra (data2 K)) x).functor.obj ((toDerived (dgAlgebra (data2 K))).obj (trivialModule (data2 K))) ≅ ((toDerived (dgAlgebra (data2 K))).obj (trivialModule (data2 K)))⟦dpicResidueShiftIndex2 K x⟧)  :=
  originalDPicResidueEndAlgAut2_eq_of_iso K x e

def characteristic2_residueAlgebra1  :=
  originalResidueEndAlgEquiv1 (ZMod 2)

def characteristic2_ringComparison1  :=
  originalResidueEndAlgEquiv1_toRingEquiv (ZMod 2)

def characteristic2_endAut1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicResidueEndAlgAut1 (ZMod 2) x

def characteristic2_extAut1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicExtAlgAut1 (ZMod 2) x

def characteristic2_matrix1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicMatrixParameter1 (ZMod 2) x

def characteristic2_matrixSpec1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicMatrixParameter1_spec (ZMod 2) x

def characteristic2_parameter1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicParameter1 (ZMod 2) x

def characteristic2_choiceIndependent1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2)))) (e : (dpicModuleEquivalence (dgAlgebra (data1 (ZMod 2))) x).functor.obj ((toDerived (dgAlgebra (data1 (ZMod 2)))).obj (trivialModule (data1 (ZMod 2)))) ≅ ((toDerived (dgAlgebra (data1 (ZMod 2)))).obj (trivialModule (data1 (ZMod 2))))⟦dpicResidueShiftIndex1 (ZMod 2) x⟧)  :=
  originalDPicResidueEndAlgAut1_eq_of_iso (ZMod 2) x e

def characteristic2_residueAlgebra2  :=
  originalResidueEndAlgEquiv2 (ZMod 2)

def characteristic2_ringComparison2  :=
  originalResidueEndAlgEquiv2_toRingEquiv (ZMod 2)

def characteristic2_endAut2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicResidueEndAlgAut2 (ZMod 2) x

def characteristic2_extAut2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicExtAlgAut2 (ZMod 2) x

def characteristic2_matrix2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicMatrixParameter2 (ZMod 2) x

def characteristic2_matrixSpec2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicMatrixParameter2_spec (ZMod 2) x

def characteristic2_parameter2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicParameter2 (ZMod 2) x

def characteristic2_choiceIndependent2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2)))) (e : (dpicModuleEquivalence (dgAlgebra (data2 (ZMod 2))) x).functor.obj ((toDerived (dgAlgebra (data2 (ZMod 2)))).obj (trivialModule (data2 (ZMod 2)))) ≅ ((toDerived (dgAlgebra (data2 (ZMod 2)))).obj (trivialModule (data2 (ZMod 2))))⟦dpicResidueShiftIndex2 (ZMod 2) x⟧)  :=
  originalDPicResidueEndAlgAut2_eq_of_iso (ZMod 2) x e

end
end MaoLuResidueParameters.Examples
