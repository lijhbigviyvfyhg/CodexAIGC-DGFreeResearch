import MaoLuFullEvaluation.PaperEvaluation
namespace MaoLuFullEvaluation.Examples
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuKoszulBimodules
open MaoLuKoszulGenerators MaoLuFiniteCohomology MaoLuKoszulEvaluation
noncomputable section
def rational_kernelFinite1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicHomKernel_finite1 ℚ x

def rational_fullEvaluationQuasiIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicFullEvaluation1_quasiIso ℚ x

def rational_fullEvaluationIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicFullEvaluationIso1 ℚ x

def rational_extraRightEvaluationQuasiIso1 (N : Bimod (dgAlgebra (data1 ℚ)) (dgAlgebra (data2 ℚ))) (hN : finiteCohomology (dgAlgebra (data1 ℚ)) ((toDerived (dgAlgebra (data1 ℚ))).obj (InternalBimodule.toLeftModule N)))  :=
  originalFiniteFullEvaluation1_quasiIso ℚ (dgAlgebra (data2 ℚ)) N hN

def rational_extraRightEvaluationIso1 (N : Bimod (dgAlgebra (data1 ℚ)) (dgAlgebra (data2 ℚ))) (hN : finiteCohomology (dgAlgebra (data1 ℚ)) ((toDerived (dgAlgebra (data1 ℚ))).obj (InternalBimodule.toLeftModule N)))  :=
  originalFiniteFullEvaluationIso1 ℚ (dgAlgebra (data2 ℚ)) N hN

def rational_compactStrictUnit1 (M : LeftModule (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (hM : IsKProjective M) (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := ℚ) (Truncated ℚ 3))).obj M))  :=
  strictUnit_quasiIso_of_compact_projective (koszulBimodule1 ℚ) (koszulLeft_isKProjective1 ℚ) (koszulRightActionUnit1_quasiIso ℚ) M hM hcompact

def rational_HomReflects1 (M N : LeftModule (dgAlgebra (data1 ℚ))) (f : M ⟶ N) (hM : finiteCohomology (dgAlgebra (data1 ℚ)) ((toDerived (dgAlgebra (data1 ℚ))).obj M)) (hN : finiteCohomology (dgAlgebra (data1 ℚ)) ((toDerived (dgAlgebra (data1 ℚ))).obj N)) (hf : IsQuasiIso ((bimoduleHomModuleFunctor (koszulBimodule1 ℚ)).map f))  :=
  Hom_reflects_quasiIso_on_cells (koszulBimodule1 ℚ) (koszulLeft_isKProjective1 ℚ) (koszulRightActionUnit1_quasiIso ℚ) f ((koszulCovariantSourceCells_iff1 ℚ _).2 hM) ((koszulCovariantSourceCells_iff1 ℚ _).2 hN) hf

def rational_HomCompact1 (N : LeftModule (dgAlgebra (data1 ℚ))) (hN : finiteCohomology (dgAlgebra (data1 ℚ)) ((toDerived (dgAlgebra (data1 ℚ))).obj N))  :=
  Hom_object_compact_on_cells (koszulBimodule1 ℚ) (koszulLeft_isKProjective1 ℚ) (koszulRightActionUnit1_quasiIso ℚ) N ((koszulCovariantSourceCells_iff1 ℚ _).2 hN)

def rational_kernelFinite2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicHomKernel_finite2 ℚ x

def rational_fullEvaluationQuasiIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicFullEvaluation2_quasiIso ℚ x

def rational_fullEvaluationIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicFullEvaluationIso2 ℚ x

def rational_extraRightEvaluationQuasiIso2 (N : Bimod (dgAlgebra (data2 ℚ)) (dgAlgebra (data1 ℚ))) (hN : finiteCohomology (dgAlgebra (data2 ℚ)) ((toDerived (dgAlgebra (data2 ℚ))).obj (InternalBimodule.toLeftModule N)))  :=
  originalFiniteFullEvaluation2_quasiIso ℚ (dgAlgebra (data1 ℚ)) N hN

def rational_extraRightEvaluationIso2 (N : Bimod (dgAlgebra (data2 ℚ)) (dgAlgebra (data1 ℚ))) (hN : finiteCohomology (dgAlgebra (data2 ℚ)) ((toDerived (dgAlgebra (data2 ℚ))).obj (InternalBimodule.toLeftModule N)))  :=
  originalFiniteFullEvaluationIso2 ℚ (dgAlgebra (data1 ℚ)) N hN

def rational_compactStrictUnit2 (M : LeftModule (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (hM : IsKProjective M) (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := ℚ) (Truncated ℚ 4))).obj M))  :=
  strictUnit_quasiIso_of_compact_projective (koszulBimodule2 ℚ) (koszulLeft_isKProjective2 ℚ) (koszulRightActionUnit2_quasiIso ℚ) M hM hcompact

def rational_HomReflects2 (M N : LeftModule (dgAlgebra (data2 ℚ))) (f : M ⟶ N) (hM : finiteCohomology (dgAlgebra (data2 ℚ)) ((toDerived (dgAlgebra (data2 ℚ))).obj M)) (hN : finiteCohomology (dgAlgebra (data2 ℚ)) ((toDerived (dgAlgebra (data2 ℚ))).obj N)) (hf : IsQuasiIso ((bimoduleHomModuleFunctor (koszulBimodule2 ℚ)).map f))  :=
  Hom_reflects_quasiIso_on_cells (koszulBimodule2 ℚ) (koszulLeft_isKProjective2 ℚ) (koszulRightActionUnit2_quasiIso ℚ) f ((koszulCovariantSourceCells_iff2 ℚ _).2 hM) ((koszulCovariantSourceCells_iff2 ℚ _).2 hN) hf

def rational_HomCompact2 (N : LeftModule (dgAlgebra (data2 ℚ))) (hN : finiteCohomology (dgAlgebra (data2 ℚ)) ((toDerived (dgAlgebra (data2 ℚ))).obj N))  :=
  Hom_object_compact_on_cells (koszulBimodule2 ℚ) (koszulLeft_isKProjective2 ℚ) (koszulRightActionUnit2_quasiIso ℚ) N ((koszulCovariantSourceCells_iff2 ℚ _).2 hN)

def paper_kernelFinite1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicHomKernel_finite1 K x

def paper_fullEvaluationQuasiIso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicFullEvaluation1_quasiIso K x

def paper_fullEvaluationIso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicFullEvaluationIso1 K x

def paper_extraRightEvaluationQuasiIso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : Bimod (dgAlgebra (data1 K)) (dgAlgebra (data2 K))) (hN : finiteCohomology (dgAlgebra (data1 K)) ((toDerived (dgAlgebra (data1 K))).obj (InternalBimodule.toLeftModule N)))  :=
  originalFiniteFullEvaluation1_quasiIso K (dgAlgebra (data2 K)) N hN

def paper_extraRightEvaluationIso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : Bimod (dgAlgebra (data1 K)) (dgAlgebra (data2 K))) (hN : finiteCohomology (dgAlgebra (data1 K)) ((toDerived (dgAlgebra (data1 K))).obj (InternalBimodule.toLeftModule N)))  :=
  originalFiniteFullEvaluationIso1 K (dgAlgebra (data2 K)) N hN

def paper_compactStrictUnit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (M : LeftModule (constantAlgebra (R := K) (Truncated K 3))) (hM : IsKProjective M) (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := K) (Truncated K 3))).obj M))  :=
  strictUnit_quasiIso_of_compact_projective (koszulBimodule1 K) (koszulLeft_isKProjective1 K) (koszulRightActionUnit1_quasiIso K) M hM hcompact

def paper_HomReflects1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (M N : LeftModule (dgAlgebra (data1 K))) (f : M ⟶ N) (hM : finiteCohomology (dgAlgebra (data1 K)) ((toDerived (dgAlgebra (data1 K))).obj M)) (hN : finiteCohomology (dgAlgebra (data1 K)) ((toDerived (dgAlgebra (data1 K))).obj N)) (hf : IsQuasiIso ((bimoduleHomModuleFunctor (koszulBimodule1 K)).map f))  :=
  Hom_reflects_quasiIso_on_cells (koszulBimodule1 K) (koszulLeft_isKProjective1 K) (koszulRightActionUnit1_quasiIso K) f ((koszulCovariantSourceCells_iff1 K _).2 hM) ((koszulCovariantSourceCells_iff1 K _).2 hN) hf

def paper_HomCompact1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : LeftModule (dgAlgebra (data1 K))) (hN : finiteCohomology (dgAlgebra (data1 K)) ((toDerived (dgAlgebra (data1 K))).obj N))  :=
  Hom_object_compact_on_cells (koszulBimodule1 K) (koszulLeft_isKProjective1 K) (koszulRightActionUnit1_quasiIso K) N ((koszulCovariantSourceCells_iff1 K _).2 hN)

def paper_kernelFinite2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicHomKernel_finite2 K x

def paper_fullEvaluationQuasiIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicFullEvaluation2_quasiIso K x

def paper_fullEvaluationIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicFullEvaluationIso2 K x

def paper_extraRightEvaluationQuasiIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : Bimod (dgAlgebra (data2 K)) (dgAlgebra (data1 K))) (hN : finiteCohomology (dgAlgebra (data2 K)) ((toDerived (dgAlgebra (data2 K))).obj (InternalBimodule.toLeftModule N)))  :=
  originalFiniteFullEvaluation2_quasiIso K (dgAlgebra (data1 K)) N hN

def paper_extraRightEvaluationIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : Bimod (dgAlgebra (data2 K)) (dgAlgebra (data1 K))) (hN : finiteCohomology (dgAlgebra (data2 K)) ((toDerived (dgAlgebra (data2 K))).obj (InternalBimodule.toLeftModule N)))  :=
  originalFiniteFullEvaluationIso2 K (dgAlgebra (data1 K)) N hN

def paper_compactStrictUnit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (M : LeftModule (constantAlgebra (R := K) (Truncated K 4))) (hM : IsKProjective M) (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := K) (Truncated K 4))).obj M))  :=
  strictUnit_quasiIso_of_compact_projective (koszulBimodule2 K) (koszulLeft_isKProjective2 K) (koszulRightActionUnit2_quasiIso K) M hM hcompact

def paper_HomReflects2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (M N : LeftModule (dgAlgebra (data2 K))) (f : M ⟶ N) (hM : finiteCohomology (dgAlgebra (data2 K)) ((toDerived (dgAlgebra (data2 K))).obj M)) (hN : finiteCohomology (dgAlgebra (data2 K)) ((toDerived (dgAlgebra (data2 K))).obj N)) (hf : IsQuasiIso ((bimoduleHomModuleFunctor (koszulBimodule2 K)).map f))  :=
  Hom_reflects_quasiIso_on_cells (koszulBimodule2 K) (koszulLeft_isKProjective2 K) (koszulRightActionUnit2_quasiIso K) f ((koszulCovariantSourceCells_iff2 K _).2 hM) ((koszulCovariantSourceCells_iff2 K _).2 hN) hf

def paper_HomCompact2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : LeftModule (dgAlgebra (data2 K))) (hN : finiteCohomology (dgAlgebra (data2 K)) ((toDerived (dgAlgebra (data2 K))).obj N))  :=
  Hom_object_compact_on_cells (koszulBimodule2 K) (koszulLeft_isKProjective2 K) (koszulRightActionUnit2_quasiIso K) N ((koszulCovariantSourceCells_iff2 K _).2 hN)

def characteristic2_kernelFinite1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicHomKernel_finite1 (ZMod 2) x

def characteristic2_fullEvaluationQuasiIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicFullEvaluation1_quasiIso (ZMod 2) x

def characteristic2_fullEvaluationIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicFullEvaluationIso1 (ZMod 2) x

def characteristic2_extraRightEvaluationQuasiIso1 (N : Bimod (dgAlgebra (data1 (ZMod 2))) (dgAlgebra (data2 (ZMod 2)))) (hN : finiteCohomology (dgAlgebra (data1 (ZMod 2))) ((toDerived (dgAlgebra (data1 (ZMod 2)))).obj (InternalBimodule.toLeftModule N)))  :=
  originalFiniteFullEvaluation1_quasiIso (ZMod 2) (dgAlgebra (data2 (ZMod 2))) N hN

def characteristic2_extraRightEvaluationIso1 (N : Bimod (dgAlgebra (data1 (ZMod 2))) (dgAlgebra (data2 (ZMod 2)))) (hN : finiteCohomology (dgAlgebra (data1 (ZMod 2))) ((toDerived (dgAlgebra (data1 (ZMod 2)))).obj (InternalBimodule.toLeftModule N)))  :=
  originalFiniteFullEvaluationIso1 (ZMod 2) (dgAlgebra (data2 (ZMod 2))) N hN

def characteristic2_compactStrictUnit1 (M : LeftModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (hM : IsKProjective M) (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))).obj M))  :=
  strictUnit_quasiIso_of_compact_projective (koszulBimodule1 (ZMod 2)) (koszulLeft_isKProjective1 (ZMod 2)) (koszulRightActionUnit1_quasiIso (ZMod 2)) M hM hcompact

def characteristic2_HomReflects1 (M N : LeftModule (dgAlgebra (data1 (ZMod 2)))) (f : M ⟶ N) (hM : finiteCohomology (dgAlgebra (data1 (ZMod 2))) ((toDerived (dgAlgebra (data1 (ZMod 2)))).obj M)) (hN : finiteCohomology (dgAlgebra (data1 (ZMod 2))) ((toDerived (dgAlgebra (data1 (ZMod 2)))).obj N)) (hf : IsQuasiIso ((bimoduleHomModuleFunctor (koszulBimodule1 (ZMod 2))).map f))  :=
  Hom_reflects_quasiIso_on_cells (koszulBimodule1 (ZMod 2)) (koszulLeft_isKProjective1 (ZMod 2)) (koszulRightActionUnit1_quasiIso (ZMod 2)) f ((koszulCovariantSourceCells_iff1 (ZMod 2) _).2 hM) ((koszulCovariantSourceCells_iff1 (ZMod 2) _).2 hN) hf

def characteristic2_HomCompact1 (N : LeftModule (dgAlgebra (data1 (ZMod 2)))) (hN : finiteCohomology (dgAlgebra (data1 (ZMod 2))) ((toDerived (dgAlgebra (data1 (ZMod 2)))).obj N))  :=
  Hom_object_compact_on_cells (koszulBimodule1 (ZMod 2)) (koszulLeft_isKProjective1 (ZMod 2)) (koszulRightActionUnit1_quasiIso (ZMod 2)) N ((koszulCovariantSourceCells_iff1 (ZMod 2) _).2 hN)

def characteristic2_kernelFinite2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicHomKernel_finite2 (ZMod 2) x

def characteristic2_fullEvaluationQuasiIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicFullEvaluation2_quasiIso (ZMod 2) x

def characteristic2_fullEvaluationIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicFullEvaluationIso2 (ZMod 2) x

def characteristic2_extraRightEvaluationQuasiIso2 (N : Bimod (dgAlgebra (data2 (ZMod 2))) (dgAlgebra (data1 (ZMod 2)))) (hN : finiteCohomology (dgAlgebra (data2 (ZMod 2))) ((toDerived (dgAlgebra (data2 (ZMod 2)))).obj (InternalBimodule.toLeftModule N)))  :=
  originalFiniteFullEvaluation2_quasiIso (ZMod 2) (dgAlgebra (data1 (ZMod 2))) N hN

def characteristic2_extraRightEvaluationIso2 (N : Bimod (dgAlgebra (data2 (ZMod 2))) (dgAlgebra (data1 (ZMod 2)))) (hN : finiteCohomology (dgAlgebra (data2 (ZMod 2))) ((toDerived (dgAlgebra (data2 (ZMod 2)))).obj (InternalBimodule.toLeftModule N)))  :=
  originalFiniteFullEvaluationIso2 (ZMod 2) (dgAlgebra (data1 (ZMod 2))) N hN

def characteristic2_compactStrictUnit2 (M : LeftModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (hM : IsKProjective M) (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))).obj M))  :=
  strictUnit_quasiIso_of_compact_projective (koszulBimodule2 (ZMod 2)) (koszulLeft_isKProjective2 (ZMod 2)) (koszulRightActionUnit2_quasiIso (ZMod 2)) M hM hcompact

def characteristic2_HomReflects2 (M N : LeftModule (dgAlgebra (data2 (ZMod 2)))) (f : M ⟶ N) (hM : finiteCohomology (dgAlgebra (data2 (ZMod 2))) ((toDerived (dgAlgebra (data2 (ZMod 2)))).obj M)) (hN : finiteCohomology (dgAlgebra (data2 (ZMod 2))) ((toDerived (dgAlgebra (data2 (ZMod 2)))).obj N)) (hf : IsQuasiIso ((bimoduleHomModuleFunctor (koszulBimodule2 (ZMod 2))).map f))  :=
  Hom_reflects_quasiIso_on_cells (koszulBimodule2 (ZMod 2)) (koszulLeft_isKProjective2 (ZMod 2)) (koszulRightActionUnit2_quasiIso (ZMod 2)) f ((koszulCovariantSourceCells_iff2 (ZMod 2) _).2 hM) ((koszulCovariantSourceCells_iff2 (ZMod 2) _).2 hN) hf

def characteristic2_HomCompact2 (N : LeftModule (dgAlgebra (data2 (ZMod 2)))) (hN : finiteCohomology (dgAlgebra (data2 (ZMod 2))) ((toDerived (dgAlgebra (data2 (ZMod 2)))).obj N))  :=
  Hom_object_compact_on_cells (koszulBimodule2 (ZMod 2)) (koszulLeft_isKProjective2 (ZMod 2)) (koszulRightActionUnit2_quasiIso (ZMod 2)) N ((koszulCovariantSourceCells_iff2 (ZMod 2) _).2 hN)

end
end MaoLuFullEvaluation.Examples
