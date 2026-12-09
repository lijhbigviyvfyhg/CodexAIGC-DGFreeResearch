import MaoLuKoszulBimodules.KoszulHomComparison
import MaoLuKoszulBimodules.EndRepresentation
namespace MaoLuKoszulBimodules.Examples
noncomputable section
def rational_koszulBimodule1  :=
  koszulBimodule1 ℚ

def rational_koszulBimodule2  :=
  koszulBimodule2 ℚ

def rational_koszulEndRepresentation1_quasiIso  :=
  koszulEndRepresentation1_quasiIso ℚ

def rational_koszulEndRepresentation2_quasiIso  :=
  koszulEndRepresentation2_quasiIso ℚ

def rational_paperExtComponentIso1  :=
  paperExtComponentIso1 (k := ℚ) 5

def rational_paperExtComponentIso2  :=
  paperExtComponentIso2 (k := ℚ) (-2)

def rational_resolutionExt1_isKInjective  :=
  resolutionExt1_isKInjective (k := ℚ)

def rational_resolutionExt2_isKInjective  :=
  resolutionExt2_isKInjective (k := ℚ)

def rational_paperExtUnitDG1_quasiIso  :=
  paperExtUnitDG1_quasiIso (k := ℚ)

def rational_paperExtUnitDG2_quasiIso  :=
  paperExtUnitDG2_quasiIso (k := ℚ)

def rational_koszulEndRestriction1_quasiIso  :=
  koszulEndRestriction1_quasiIso (k := ℚ)

def rational_koszulEndRestriction2_quasiIso  :=
  koszulEndRestriction2_quasiIso (k := ℚ)

def paper_koszulBimodule1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulBimodule1 K

def paper_koszulBimodule2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulBimodule2 K

def paper_koszulEndRepresentation1_quasiIso (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulEndRepresentation1_quasiIso K

def paper_koszulEndRepresentation2_quasiIso (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulEndRepresentation2_quasiIso K

def paper_paperExtComponentIso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  paperExtComponentIso1 (k := K) 5

def paper_paperExtComponentIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  paperExtComponentIso2 (k := K) (-2)

def paper_resolutionExt1_isKInjective (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  resolutionExt1_isKInjective (k := K)

def paper_resolutionExt2_isKInjective (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  resolutionExt2_isKInjective (k := K)

def paper_paperExtUnitDG1_quasiIso (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  paperExtUnitDG1_quasiIso (k := K)

def paper_paperExtUnitDG2_quasiIso (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  paperExtUnitDG2_quasiIso (k := K)

def paper_koszulEndRestriction1_quasiIso (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulEndRestriction1_quasiIso (k := K)

def paper_koszulEndRestriction2_quasiIso (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulEndRestriction2_quasiIso (k := K)

def characteristic2_koszulBimodule1  :=
  koszulBimodule1 (ZMod 2)

def characteristic2_koszulBimodule2  :=
  koszulBimodule2 (ZMod 2)

def characteristic2_koszulEndRepresentation1_quasiIso  :=
  koszulEndRepresentation1_quasiIso (ZMod 2)

def characteristic2_koszulEndRepresentation2_quasiIso  :=
  koszulEndRepresentation2_quasiIso (ZMod 2)

def characteristic2_paperExtComponentIso1  :=
  paperExtComponentIso1 (k := (ZMod 2)) 5

def characteristic2_paperExtComponentIso2  :=
  paperExtComponentIso2 (k := (ZMod 2)) (-2)

def characteristic2_resolutionExt1_isKInjective  :=
  resolutionExt1_isKInjective (k := (ZMod 2))

def characteristic2_resolutionExt2_isKInjective  :=
  resolutionExt2_isKInjective (k := (ZMod 2))

def characteristic2_paperExtUnitDG1_quasiIso  :=
  paperExtUnitDG1_quasiIso (k := (ZMod 2))

def characteristic2_paperExtUnitDG2_quasiIso  :=
  paperExtUnitDG2_quasiIso (k := (ZMod 2))

def characteristic2_koszulEndRestriction1_quasiIso  :=
  koszulEndRestriction1_quasiIso (k := (ZMod 2))

def characteristic2_koszulEndRestriction2_quasiIso  :=
  koszulEndRestriction2_quasiIso (k := (ZMod 2))

end
end MaoLuKoszulBimodules.Examples
