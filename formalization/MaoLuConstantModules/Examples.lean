import MaoLuConstantModules.EndModels

namespace MaoLuConstantModules.Examples
open CategoryTheory DGAlgebra MaoLuKoszulDual MaoLuExt
noncomputable section

def rational_constant1 := constantModuleEquivalence (R := ℚ) (S := Truncated ℚ 3)
def rational_derived1 := ordinaryDerivedEquivalence (R := ℚ) (S := Truncated ℚ 3)
def rational_end1 := endOrdinaryModel1 ℚ
theorem rational_quasiIso1
    {M N : LeftModule (constantAlgebra (R := ℚ) (Truncated ℚ 3))} (f : M ⟶ N) :
    QuasiIso ((toOrdinary (R := ℚ) (S := Truncated ℚ 3)).map f) ↔
      QuasiIso f.hom := toOrdinary_quasiIso_iff f

def rational_constant2 := constantModuleEquivalence (R := ℚ) (S := Truncated ℚ 4)
def rational_derived2 := ordinaryDerivedEquivalence (R := ℚ) (S := Truncated ℚ 4)
def rational_end2 := endOrdinaryModel2 ℚ
theorem rational_quasiIso2
    {M N : LeftModule (constantAlgebra (R := ℚ) (Truncated ℚ 4))} (f : M ⟶ N) :
    QuasiIso ((toOrdinary (R := ℚ) (S := Truncated ℚ 4)).map f) ↔
      QuasiIso f.hom := toOrdinary_quasiIso_iff f

def paper_constant1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := constantModuleEquivalence (R := K) (S := Truncated K 3)
def paper_derived1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := ordinaryDerivedEquivalence (R := K) (S := Truncated K 3)
def paper_end1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := endOrdinaryModel1 K
theorem paper_quasiIso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    {M N : LeftModule (constantAlgebra (R := K) (Truncated K 3))} (f : M ⟶ N) :
    QuasiIso ((toOrdinary (R := K) (S := Truncated K 3)).map f) ↔
      QuasiIso f.hom := toOrdinary_quasiIso_iff f

def paper_constant2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := constantModuleEquivalence (R := K) (S := Truncated K 4)
def paper_derived2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := ordinaryDerivedEquivalence (R := K) (S := Truncated K 4)
def paper_end2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := endOrdinaryModel2 K
theorem paper_quasiIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    {M N : LeftModule (constantAlgebra (R := K) (Truncated K 4))} (f : M ⟶ N) :
    QuasiIso ((toOrdinary (R := K) (S := Truncated K 4)).map f) ↔
      QuasiIso f.hom := toOrdinary_quasiIso_iff f

def integer_constant1 := constantModuleEquivalence (R := ℤ) (S := Truncated ℤ 3)
def integer_derived1 := ordinaryDerivedEquivalence (R := ℤ) (S := Truncated ℤ 3)
def integer_end1 := endOrdinaryModel1 ℤ
theorem integer_quasiIso1
    {M N : LeftModule (constantAlgebra (R := ℤ) (Truncated ℤ 3))} (f : M ⟶ N) :
    QuasiIso ((toOrdinary (R := ℤ) (S := Truncated ℤ 3)).map f) ↔
      QuasiIso f.hom := toOrdinary_quasiIso_iff f

def integer_constant2 := constantModuleEquivalence (R := ℤ) (S := Truncated ℤ 4)
def integer_derived2 := ordinaryDerivedEquivalence (R := ℤ) (S := Truncated ℤ 4)
def integer_end2 := endOrdinaryModel2 ℤ
theorem integer_quasiIso2
    {M N : LeftModule (constantAlgebra (R := ℤ) (Truncated ℤ 4))} (f : M ⟶ N) :
    QuasiIso ((toOrdinary (R := ℤ) (S := Truncated ℤ 4)).map f) ↔
      QuasiIso f.hom := toOrdinary_quasiIso_iff f

def characteristic2_constant1 := constantModuleEquivalence (R := (ZMod 2)) (S := Truncated (ZMod 2) 3)
def characteristic2_derived1 := ordinaryDerivedEquivalence (R := (ZMod 2)) (S := Truncated (ZMod 2) 3)
def characteristic2_end1 := endOrdinaryModel1 (ZMod 2)
theorem characteristic2_quasiIso1
    {M N : LeftModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))} (f : M ⟶ N) :
    QuasiIso ((toOrdinary (R := (ZMod 2)) (S := Truncated (ZMod 2) 3)).map f) ↔
      QuasiIso f.hom := toOrdinary_quasiIso_iff f

def characteristic2_constant2 := constantModuleEquivalence (R := (ZMod 2)) (S := Truncated (ZMod 2) 4)
def characteristic2_derived2 := ordinaryDerivedEquivalence (R := (ZMod 2)) (S := Truncated (ZMod 2) 4)
def characteristic2_end2 := endOrdinaryModel2 (ZMod 2)
theorem characteristic2_quasiIso2
    {M N : LeftModule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))} (f : M ⟶ N) :
    QuasiIso ((toOrdinary (R := (ZMod 2)) (S := Truncated (ZMod 2) 4)).map f) ↔
      QuasiIso f.hom := toOrdinary_quasiIso_iff f

end
end MaoLuConstantModules.Examples
