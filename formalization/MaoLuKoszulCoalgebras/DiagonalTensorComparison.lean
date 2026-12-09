import MaoLuKoszulCoalgebras.TensorDifferentialFormulas
import MaoLuKoszulCoalgebras.TensorActionFormulas
import MaoLuA1Diagonal.TailCancellation

namespace MaoLuKoszulCoalgebras
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open scoped TensorProduct
noncomputable section
variable (k : Type) [Field k]

def coalgebraDiagonal1 : LeftModule (enveloping (MaoLuA1Diagonal.A1 k) (MaoLuA1Diagonal.A1 k)) :=
  pairTensorModule (diagonalCoefficients1 k)

def coalgebraDiagonal2 : LeftModule (enveloping (MaoLuFreeDiagonal.A2 k) (MaoLuFreeDiagonal.A2 k)) :=
  tripleTensorModule (diagonalCoefficients2 k)

def coalgebraDiagonalIso1 : coalgebraDiagonal1 k≅diagonalCandidate1 k :=
  pairTensorIso (diagonalCoefficients1 k)

def coalgebraDiagonalIso2 : coalgebraDiagonal2 k≅diagonalCandidate2 k :=
  tripleTensorIso (diagonalCoefficients2 k)

def coalgebraDiagonalAugmentation1 : coalgebraDiagonal1 k⟶diagonal (MaoLuA1Diagonal.A1 k) :=
  (coalgebraDiagonalIso1 k).hom ≫ diagonalAugmentation1 k

def coalgebraDiagonalAugmentation2 : coalgebraDiagonal2 k⟶diagonal (MaoLuFreeDiagonal.A2 k) :=
  (coalgebraDiagonalIso2 k).hom ≫ diagonalAugmentation2 k

theorem coalgebraDiagonalAugmentation1_quasiIso : IsQuasiIso (coalgebraDiagonalAugmentation1 k) := by
  change QuasiIso ((coalgebraDiagonalIso1 k).hom.hom ≫ (diagonalAugmentation1 k).hom)
  haveI : IsIso (coalgebraDiagonalIso1 k).hom.hom :=
    inferInstanceAs (IsIso ((forgetModule _).mapIso (coalgebraDiagonalIso1 k)).hom)
  haveI : QuasiIso (diagonalAugmentation1 k).hom := MaoLuA1Diagonal.diagonalAugmentation1_quasiIso k
  exact DGAlgebra.quasiIso_comp _ _

theorem coalgebraDiagonalAugmentation2_quasiIso : IsQuasiIso (coalgebraDiagonalAugmentation2 k) := by
  change QuasiIso ((coalgebraDiagonalIso2 k).hom.hom ≫ (diagonalAugmentation2 k).hom)
  haveI : IsIso (coalgebraDiagonalIso2 k).hom.hom :=
    inferInstanceAs (IsIso ((forgetModule _).mapIso (coalgebraDiagonalIso2 k)).hom)
  haveI : QuasiIso (diagonalAugmentation2 k).hom := MaoLuFreeDiagonal.diagonalAugmentation2_quasiIso k
  exact DGAlgebra.quasiIso_comp _ _

def coalgebraDiagonalBimodule1 : Bimod (MaoLuA1Diagonal.A1 k) (MaoLuA1Diagonal.A1 k) :=
  fromEnvelopingBimod (coalgebraDiagonal1 k)

def coalgebraDiagonalBimodule2 : Bimod (MaoLuFreeDiagonal.A2 k) (MaoLuFreeDiagonal.A2 k) :=
  fromEnvelopingBimod (coalgebraDiagonal2 k)

def coalgebraDiagonalBimoduleAugmentation1 :
    coalgebraDiagonalBimodule1 k⟶Bimod.regular (MaoLuA1Diagonal.A1 k) :=
  (fromEnvelopingFunctor _ _).map (coalgebraDiagonalAugmentation1 k) ≫
    (fromToIso (Bimod.regular (MaoLuA1Diagonal.A1 k))).hom

def coalgebraDiagonalBimoduleAugmentation2 :
    coalgebraDiagonalBimodule2 k⟶Bimod.regular (MaoLuFreeDiagonal.A2 k) :=
  (fromEnvelopingFunctor _ _).map (coalgebraDiagonalAugmentation2 k) ≫
    (fromToIso (Bimod.regular (MaoLuFreeDiagonal.A2 k))).hom

theorem coalgebraDiagonalBimoduleAugmentation1_quasiIso :
    QuasiIso (coalgebraDiagonalBimoduleAugmentation1 k).hom := by
  change QuasiIso ((coalgebraDiagonalAugmentation1 k).hom ≫ 𝟙 _)
  haveI : QuasiIso (coalgebraDiagonalAugmentation1 k).hom := coalgebraDiagonalAugmentation1_quasiIso k
  exact DGAlgebra.quasiIso_comp _ _

theorem coalgebraDiagonalBimoduleAugmentation2_quasiIso :
    QuasiIso (coalgebraDiagonalBimoduleAugmentation2 k).hom := by
  change QuasiIso ((coalgebraDiagonalAugmentation2 k).hom ≫ 𝟙 _)
  haveI : QuasiIso (coalgebraDiagonalAugmentation2 k).hom := coalgebraDiagonalAugmentation2_quasiIso k
  exact DGAlgebra.quasiIso_comp _ _

def coalgebraDiagonalDerivedIso1 :
    (toDerivedBimodule _ _).obj (coalgebraDiagonalBimodule1 k)≅
      (toDerivedBimodule _ _).obj (Bimod.regular (MaoLuA1Diagonal.A1 k)) := by
  haveI : IsIso ((toDerivedBimodule _ _).map (coalgebraDiagonalBimoduleAugmentation1 k)) :=
    (toDerivedBimodule_map_isIso_iff _ _ (coalgebraDiagonalBimoduleAugmentation1 k)).2
      (coalgebraDiagonalBimoduleAugmentation1_quasiIso k)
  exact asIso ((toDerivedBimodule _ _).map (coalgebraDiagonalBimoduleAugmentation1 k))

def coalgebraDiagonalDerivedIso2 :
    (toDerivedBimodule _ _).obj (coalgebraDiagonalBimodule2 k)≅
      (toDerivedBimodule _ _).obj (Bimod.regular (MaoLuFreeDiagonal.A2 k)) := by
  haveI : IsIso ((toDerivedBimodule _ _).map (coalgebraDiagonalBimoduleAugmentation2 k)) :=
    (toDerivedBimodule_map_isIso_iff _ _ (coalgebraDiagonalBimoduleAugmentation2 k)).2
      (coalgebraDiagonalBimoduleAugmentation2_quasiIso k)
  exact asIso ((toDerivedBimodule _ _).map (coalgebraDiagonalBimoduleAugmentation2 k))

end
end MaoLuKoszulCoalgebras
