import MaoLuLocalPicard.PicardNonisomorphism

namespace MaoLuLocalPicard.Examples
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuBimod MaoLuDerivedTensor MaoLuTwistFaithful MaoLuCentralBimod MaoLuBimoduleNormalForms
noncomputable section

def rational_normal_form3 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3))) (hP : IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) P) :=
  truncated3_every_tilting_automorphism_normal_form P hP

def rational_aut_classification3  :=
  truncated3DPicAutEquiv (k := ℚ)

def rational_matrix_classification3  :=
  truncated3DPicMatrixEquiv ℚ

def rational_matrix_surjective3  :=
  shiftMatrix1_surjective ℚ

def rational_End_classification3  :=
  endDPicClassification1 ℚ

def rational_right_faithfulness3 (P : Bimod (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3))) (hflat : IsKFlat ((forgetRightAction _ _).obj P)) (hP : IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) ((toDerivedBimodule _ _).obj P)) (s : (MaoLuExt.Truncated ℚ 3)) (hs : (rightElementAction _ _ (constantElement (R := ℚ) s)).app P=0) :=
  tilting_leftFlat_right_scalar_faithful P hflat hP s hs

def rational_actual_automorphism3 (n : ℤ) (φ : (MaoLuExt.Truncated ℚ 3)→ₐ[ℚ](MaoLuExt.Truncated ℚ 3)) (hP : IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) ((toDerivedBimodule _ _).obj (restrictedCentral (shiftedRegular n) φ))) :=
  by
  letI : FiniteDimensional ℚ (MaoLuExt.Truncated ℚ 3) := Module.Finite.of_basis (MaoLuExt.truncatedBasis ℚ 3)
  exact tiltingRestrictedShiftAutomorphism n φ hP

def rational_normal_form4 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4))) (hP : IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) P) :=
  truncated4_every_tilting_automorphism_normal_form P hP

def rational_aut_classification4  :=
  truncated4DPicAutEquiv (k := ℚ)

def rational_matrix_classification4  :=
  truncated4DPicMatrixEquiv ℚ

def rational_matrix_surjective4  :=
  shiftMatrix2_surjective ℚ

def rational_End_classification4  :=
  endDPicClassification2 ℚ

def rational_right_faithfulness4 (P : Bimod (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4))) (hflat : IsKFlat ((forgetRightAction _ _).obj P)) (hP : IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) ((toDerivedBimodule _ _).obj P)) (s : (MaoLuExt.Truncated ℚ 4)) (hs : (rightElementAction _ _ (constantElement (R := ℚ) s)).app P=0) :=
  tilting_leftFlat_right_scalar_faithful P hflat hP s hs

def rational_actual_automorphism4 (n : ℤ) (φ : (MaoLuExt.Truncated ℚ 4)→ₐ[ℚ](MaoLuExt.Truncated ℚ 4)) (hP : IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) ((toDerivedBimodule _ _).obj (restrictedCentral (shiftedRegular n) φ))) :=
  by
  letI : FiniteDimensional ℚ (MaoLuExt.Truncated ℚ 4) := Module.Finite.of_basis (MaoLuExt.truncatedBasis ℚ 4)
  exact tiltingRestrictedShiftAutomorphism n φ hP

def rational_truncated_group_nonisomorphism  :=
  truncated_DPic_not_mulEquiv ℚ

def rational_End_group_nonisomorphism  :=
  end_DPic_not_mulEquiv ℚ

def paper_normal_form3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 3))) (hP : IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) P) :=
  truncated3_every_tilting_automorphism_normal_form P hP

def paper_aut_classification3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  truncated3DPicAutEquiv (k := K)

def paper_matrix_classification3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  truncated3DPicMatrixEquiv K

def paper_matrix_surjective3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  shiftMatrix1_surjective K

def paper_End_classification3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  endDPicClassification1 K

def paper_right_faithfulness3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : Bimod (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 3))) (hflat : IsKFlat ((forgetRightAction _ _).obj P)) (hP : IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) ((toDerivedBimodule _ _).obj P)) (s : (MaoLuExt.Truncated K 3)) (hs : (rightElementAction _ _ (constantElement (R := K) s)).app P=0) :=
  tilting_leftFlat_right_scalar_faithful P hflat hP s hs

def paper_actual_automorphism3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℤ) (φ : (MaoLuExt.Truncated K 3)→ₐ[K](MaoLuExt.Truncated K 3)) (hP : IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) ((toDerivedBimodule _ _).obj (restrictedCentral (shiftedRegular n) φ))) :=
  by
  letI : FiniteDimensional K (MaoLuExt.Truncated K 3) := Module.Finite.of_basis (MaoLuExt.truncatedBasis K 3)
  exact tiltingRestrictedShiftAutomorphism n φ hP

def paper_normal_form4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 4))) (hP : IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) P) :=
  truncated4_every_tilting_automorphism_normal_form P hP

def paper_aut_classification4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  truncated4DPicAutEquiv (k := K)

def paper_matrix_classification4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  truncated4DPicMatrixEquiv K

def paper_matrix_surjective4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  shiftMatrix2_surjective K

def paper_End_classification4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  endDPicClassification2 K

def paper_right_faithfulness4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : Bimod (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 4))) (hflat : IsKFlat ((forgetRightAction _ _).obj P)) (hP : IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) ((toDerivedBimodule _ _).obj P)) (s : (MaoLuExt.Truncated K 4)) (hs : (rightElementAction _ _ (constantElement (R := K) s)).app P=0) :=
  tilting_leftFlat_right_scalar_faithful P hflat hP s hs

def paper_actual_automorphism4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℤ) (φ : (MaoLuExt.Truncated K 4)→ₐ[K](MaoLuExt.Truncated K 4)) (hP : IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) ((toDerivedBimodule _ _).obj (restrictedCentral (shiftedRegular n) φ))) :=
  by
  letI : FiniteDimensional K (MaoLuExt.Truncated K 4) := Module.Finite.of_basis (MaoLuExt.truncatedBasis K 4)
  exact tiltingRestrictedShiftAutomorphism n φ hP

def paper_truncated_group_nonisomorphism (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  truncated_DPic_not_mulEquiv K

def paper_End_group_nonisomorphism (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  end_DPic_not_mulEquiv K

def characteristic2_normal_form3 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3))) (hP : IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) P) :=
  truncated3_every_tilting_automorphism_normal_form P hP

def characteristic2_aut_classification3  :=
  truncated3DPicAutEquiv (k := (ZMod 2))

def characteristic2_matrix_classification3  :=
  truncated3DPicMatrixEquiv (ZMod 2)

def characteristic2_matrix_surjective3  :=
  shiftMatrix1_surjective (ZMod 2)

def characteristic2_End_classification3  :=
  endDPicClassification1 (ZMod 2)

def characteristic2_right_faithfulness3 (P : Bimod (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3))) (hflat : IsKFlat ((forgetRightAction _ _).obj P)) (hP : IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) ((toDerivedBimodule _ _).obj P)) (s : (MaoLuExt.Truncated (ZMod 2) 3)) (hs : (rightElementAction _ _ (constantElement (R := (ZMod 2)) s)).app P=0) :=
  tilting_leftFlat_right_scalar_faithful P hflat hP s hs

def characteristic2_actual_automorphism3 (n : ℤ) (φ : (MaoLuExt.Truncated (ZMod 2) 3)→ₐ[(ZMod 2)](MaoLuExt.Truncated (ZMod 2) 3)) (hP : IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) ((toDerivedBimodule _ _).obj (restrictedCentral (shiftedRegular n) φ))) :=
  by
  letI : FiniteDimensional (ZMod 2) (MaoLuExt.Truncated (ZMod 2) 3) := Module.Finite.of_basis (MaoLuExt.truncatedBasis (ZMod 2) 3)
  exact tiltingRestrictedShiftAutomorphism n φ hP

def characteristic2_normal_form4 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4))) (hP : IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) P) :=
  truncated4_every_tilting_automorphism_normal_form P hP

def characteristic2_aut_classification4  :=
  truncated4DPicAutEquiv (k := (ZMod 2))

def characteristic2_matrix_classification4  :=
  truncated4DPicMatrixEquiv (ZMod 2)

def characteristic2_matrix_surjective4  :=
  shiftMatrix2_surjective (ZMod 2)

def characteristic2_End_classification4  :=
  endDPicClassification2 (ZMod 2)

def characteristic2_right_faithfulness4 (P : Bimod (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4))) (hflat : IsKFlat ((forgetRightAction _ _).obj P)) (hP : IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) ((toDerivedBimodule _ _).obj P)) (s : (MaoLuExt.Truncated (ZMod 2) 4)) (hs : (rightElementAction _ _ (constantElement (R := (ZMod 2)) s)).app P=0) :=
  tilting_leftFlat_right_scalar_faithful P hflat hP s hs

def characteristic2_actual_automorphism4 (n : ℤ) (φ : (MaoLuExt.Truncated (ZMod 2) 4)→ₐ[(ZMod 2)](MaoLuExt.Truncated (ZMod 2) 4)) (hP : IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) ((toDerivedBimodule _ _).obj (restrictedCentral (shiftedRegular n) φ))) :=
  by
  letI : FiniteDimensional (ZMod 2) (MaoLuExt.Truncated (ZMod 2) 4) := Module.Finite.of_basis (MaoLuExt.truncatedBasis (ZMod 2) 4)
  exact tiltingRestrictedShiftAutomorphism n φ hP

end
end MaoLuLocalPicard.Examples
