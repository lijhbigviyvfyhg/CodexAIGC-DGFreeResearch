import MaoLuBimoduleBidual.PaperBidual
namespace MaoLuBimoduleBidual.Examples
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulBimodules
noncomputable section
def rational_modelClass1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicResolvingRepresentative_class (dgAlgebra (data1 ℚ)) x

def rational_modelProjective1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicResolvingRepresentative_projective (dgAlgebra (data1 ℚ)) x

def rational_modelCompact1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicResolvingRepresentative_compact (dgAlgebra (data1 ℚ)) x

def rational_bidualMapQuasiIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicBidualMap1_quasiIso ℚ x

def rational_bidualIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicBidualIso1 ℚ x

def rational_bidualClass1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicBidual_class1 ℚ x

def rational_doubleDG1  :=
  doubleModuleDGFunctor (koszulBimodule1 ℚ)

def rational_fullHomogeneousUnit1 (N N' : LeftModule (dgAlgebra (data1 ℚ))) (n : ℤ) (f : aLinearCochains N N' n)  :=
  (bidualModuleDGTransformation (koszulBimodule1 ℚ)).naturality f

def rational_extraRightActionIso1 (P : Bimod (dgAlgebra (data1 ℚ)) (dgAlgebra (data2 ℚ))) (hP : IsKProjective (InternalBimodule.toLeftModule P)) (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (dgAlgebra (data1 ℚ))).obj (InternalBimodule.toLeftModule P)))  :=
  originalCompactBimoduleBidualIso1 ℚ (dgAlgebra (data2 ℚ)) P hP hcompact

def rational_modelClass2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  dpicResolvingRepresentative_class (dgAlgebra (data2 ℚ)) x

def rational_modelProjective2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  dpicResolvingRepresentative_projective (dgAlgebra (data2 ℚ)) x

def rational_modelCompact2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  dpicResolvingRepresentative_compact (dgAlgebra (data2 ℚ)) x

def rational_bidualMapQuasiIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicBidualMap2_quasiIso ℚ x

def rational_bidualIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicBidualIso2 ℚ x

def rational_bidualClass2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicBidual_class2 ℚ x

def rational_doubleDG2  :=
  doubleModuleDGFunctor (koszulBimodule2 ℚ)

def rational_fullHomogeneousUnit2 (N N' : LeftModule (dgAlgebra (data2 ℚ))) (n : ℤ) (f : aLinearCochains N N' n)  :=
  (bidualModuleDGTransformation (koszulBimodule2 ℚ)).naturality f

def rational_extraRightActionIso2 (P : Bimod (dgAlgebra (data2 ℚ)) (dgAlgebra (data1 ℚ))) (hP : IsKProjective (InternalBimodule.toLeftModule P)) (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (dgAlgebra (data2 ℚ))).obj (InternalBimodule.toLeftModule P)))  :=
  originalCompactBimoduleBidualIso2 ℚ (dgAlgebra (data1 ℚ)) P hP hcompact

def paper_modelClass1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicResolvingRepresentative_class (dgAlgebra (data1 K)) x

def paper_modelProjective1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicResolvingRepresentative_projective (dgAlgebra (data1 K)) x

def paper_modelCompact1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicResolvingRepresentative_compact (dgAlgebra (data1 K)) x

def paper_bidualMapQuasiIso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicBidualMap1_quasiIso K x

def paper_bidualIso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicBidualIso1 K x

def paper_bidualClass1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicBidual_class1 K x

def paper_doubleDG1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  doubleModuleDGFunctor (koszulBimodule1 K)

def paper_fullHomogeneousUnit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N N' : LeftModule (dgAlgebra (data1 K))) (n : ℤ) (f : aLinearCochains N N' n)  :=
  (bidualModuleDGTransformation (koszulBimodule1 K)).naturality f

def paper_extraRightActionIso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : Bimod (dgAlgebra (data1 K)) (dgAlgebra (data2 K))) (hP : IsKProjective (InternalBimodule.toLeftModule P)) (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (dgAlgebra (data1 K))).obj (InternalBimodule.toLeftModule P)))  :=
  originalCompactBimoduleBidualIso1 K (dgAlgebra (data2 K)) P hP hcompact

def paper_modelClass2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  dpicResolvingRepresentative_class (dgAlgebra (data2 K)) x

def paper_modelProjective2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  dpicResolvingRepresentative_projective (dgAlgebra (data2 K)) x

def paper_modelCompact2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  dpicResolvingRepresentative_compact (dgAlgebra (data2 K)) x

def paper_bidualMapQuasiIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicBidualMap2_quasiIso K x

def paper_bidualIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicBidualIso2 K x

def paper_bidualClass2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicBidual_class2 K x

def paper_doubleDG2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  doubleModuleDGFunctor (koszulBimodule2 K)

def paper_fullHomogeneousUnit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N N' : LeftModule (dgAlgebra (data2 K))) (n : ℤ) (f : aLinearCochains N N' n)  :=
  (bidualModuleDGTransformation (koszulBimodule2 K)).naturality f

def paper_extraRightActionIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : Bimod (dgAlgebra (data2 K)) (dgAlgebra (data1 K))) (hP : IsKProjective (InternalBimodule.toLeftModule P)) (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (dgAlgebra (data2 K))).obj (InternalBimodule.toLeftModule P)))  :=
  originalCompactBimoduleBidualIso2 K (dgAlgebra (data1 K)) P hP hcompact

def characteristic2_modelClass1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicResolvingRepresentative_class (dgAlgebra (data1 (ZMod 2))) x

def characteristic2_modelProjective1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicResolvingRepresentative_projective (dgAlgebra (data1 (ZMod 2))) x

def characteristic2_modelCompact1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicResolvingRepresentative_compact (dgAlgebra (data1 (ZMod 2))) x

def characteristic2_bidualMapQuasiIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicBidualMap1_quasiIso (ZMod 2) x

def characteristic2_bidualIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicBidualIso1 (ZMod 2) x

def characteristic2_bidualClass1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicBidual_class1 (ZMod 2) x

def characteristic2_doubleDG1  :=
  doubleModuleDGFunctor (koszulBimodule1 (ZMod 2))

def characteristic2_fullHomogeneousUnit1 (N N' : LeftModule (dgAlgebra (data1 (ZMod 2)))) (n : ℤ) (f : aLinearCochains N N' n)  :=
  (bidualModuleDGTransformation (koszulBimodule1 (ZMod 2))).naturality f

def characteristic2_extraRightActionIso1 (P : Bimod (dgAlgebra (data1 (ZMod 2))) (dgAlgebra (data2 (ZMod 2)))) (hP : IsKProjective (InternalBimodule.toLeftModule P)) (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (dgAlgebra (data1 (ZMod 2)))).obj (InternalBimodule.toLeftModule P)))  :=
  originalCompactBimoduleBidualIso1 (ZMod 2) (dgAlgebra (data2 (ZMod 2))) P hP hcompact

def characteristic2_modelClass2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  dpicResolvingRepresentative_class (dgAlgebra (data2 (ZMod 2))) x

def characteristic2_modelProjective2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  dpicResolvingRepresentative_projective (dgAlgebra (data2 (ZMod 2))) x

def characteristic2_modelCompact2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  dpicResolvingRepresentative_compact (dgAlgebra (data2 (ZMod 2))) x

def characteristic2_bidualMapQuasiIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicBidualMap2_quasiIso (ZMod 2) x

def characteristic2_bidualIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicBidualIso2 (ZMod 2) x

def characteristic2_bidualClass2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicBidual_class2 (ZMod 2) x

def characteristic2_doubleDG2  :=
  doubleModuleDGFunctor (koszulBimodule2 (ZMod 2))

def characteristic2_fullHomogeneousUnit2 (N N' : LeftModule (dgAlgebra (data2 (ZMod 2)))) (n : ℤ) (f : aLinearCochains N N' n)  :=
  (bidualModuleDGTransformation (koszulBimodule2 (ZMod 2))).naturality f

def characteristic2_extraRightActionIso2 (P : Bimod (dgAlgebra (data2 (ZMod 2))) (dgAlgebra (data1 (ZMod 2)))) (hP : IsKProjective (InternalBimodule.toLeftModule P)) (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived (dgAlgebra (data2 (ZMod 2)))).obj (InternalBimodule.toLeftModule P)))  :=
  originalCompactBimoduleBidualIso2 (ZMod 2) (dgAlgebra (data1 (ZMod 2))) P hP hcompact

end
end MaoLuBimoduleBidual.Examples
