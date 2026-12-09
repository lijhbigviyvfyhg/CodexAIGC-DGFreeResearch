import MaoLuDoubleCentralizer.PaperDoubleCentralizer

namespace MaoLuDoubleCentralizer
open Module CategoryTheory HomologicalComplex DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulBimodules MaoLuInvariants
noncomputable section
variable {k : Type} [Field k]

def koszulInjectiveResolution1 : KInjectiveResolution (residueDGModule (constant3 (k := k))) where
  target := resolutionExtModule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom
  map := paperExtUnitDG1
  injective := resolutionExt1_isKInjective
  quasiIso := paperExtUnitDG1_quasiIso

def koszulInjectiveResolution2 : KInjectiveResolution (residueDGModule (constant4 (k := k))) where
  target := resolutionExtModule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom
  map := paperExtUnitDG2
  injective := resolutionExt2_isKInjective
  quasiIso := paperExtUnitDG2_quasiIso

end
end MaoLuDoubleCentralizer
