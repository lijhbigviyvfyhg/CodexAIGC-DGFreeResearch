import MaoLuEnvelope.DerivedBimoduleModels

namespace MaoLuEnvelope
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
noncomputable section

def endBimoduleModel1 (k : Type) [Field k] :
    MaoLuBimod.DerivedBimodule (endDG1 k) (endDG1 k) ≌
      MaoLuBimod.DerivedBimodule (constantAlgebra (R:=k) (Truncated k 3))
        (constantAlgebra (R:=k) (Truncated k 3)) :=
  derivedBimoduleModel (koszulDualFormality1 k) (koszulDualFormality1 k)
    (koszulDualFormality1_quasiIso k) (koszulDualFormality1_quasiIso k)

def endBimoduleModel2 (k : Type) [Field k] :
    MaoLuBimod.DerivedBimodule (endDG2 k) (endDG2 k) ≌
      MaoLuBimod.DerivedBimodule (constantAlgebra (R:=k) (Truncated k 4))
        (constantAlgebra (R:=k) (Truncated k 4)) :=
  derivedBimoduleModel (koszulDualFormality2 k) (koszulDualFormality2 k)
    (koszulDualFormality2_quasiIso k) (koszulDualFormality2_quasiIso k)

theorem endEnveloping1_quasiIso (k : Type) [Field k] :
    QuasiIso (envelopingMap (koszulDualFormality1 k) (koszulDualFormality1 k)).hom :=
  envelopingMap_quasiIso _ _ (koszulDualFormality1_quasiIso k) (koszulDualFormality1_quasiIso k)

theorem endEnveloping2_quasiIso (k : Type) [Field k] :
    QuasiIso (envelopingMap (koszulDualFormality2 k) (koszulDualFormality2 k)).hom :=
  envelopingMap_quasiIso _ _ (koszulDualFormality2_quasiIso k) (koszulDualFormality2_quasiIso k)

def mixedEndBimoduleModel (k : Type) [Field k] :
    MaoLuBimod.DerivedBimodule (endDG1 k) (endDG2 k) ≌
      MaoLuBimod.DerivedBimodule (constantAlgebra (R:=k) (Truncated k 3))
        (constantAlgebra (R:=k) (Truncated k 4)) :=
  derivedBimoduleModel (koszulDualFormality1 k) (koszulDualFormality2 k)
    (koszulDualFormality1_quasiIso k) (koszulDualFormality2_quasiIso k)

theorem mixedEndEnveloping_quasiIso (k : Type) [Field k] :
    QuasiIso (envelopingMap (koszulDualFormality1 k) (koszulDualFormality2 k)).hom :=
  envelopingMap_quasiIso _ _ (koszulDualFormality1_quasiIso k) (koszulDualFormality2_quasiIso k)

end
end MaoLuEnvelope
