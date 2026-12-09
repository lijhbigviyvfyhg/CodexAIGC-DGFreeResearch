import MaoLuKoszulDual.EndComparisonChain
import MaoLuKoszulDual.ConstantAlgebraMap

namespace MaoLuKoszulDual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuExt MaoLuDG MaoLuResolution
noncomputable section

def koszulDualFormality1 (R : Type) [CommRing R] [Nontrivial R] :
    constantAlgebra (R:=R) (Truncated R 3) ⟶ endDG1 R :=
  (constantAlgebraIso (R:=R) (S:=Truncated R 3) (T:=zeroEnd (semiFree1 R))
    (zeroEndPresentation1 R)).hom ≫ endInclusion (semiFree1 R)

def koszulDualFormality2 (R : Type) [CommRing R] [Nontrivial R] :
    constantAlgebra (R:=R) (Truncated R 4) ⟶ endDG2 R :=
  (constantAlgebraIso (R:=R) (S:=Truncated R 4) (T:=zeroEnd (semiFree2 R))
    (zeroEndPresentation2 R)).hom ≫ endInclusion (semiFree2 R)

theorem koszulDualFormality1_quasiIso (R : Type) [CommRing R] [Nontrivial R] :
    QuasiIso (koszulDualFormality1 R).hom := by
  let e := constantAlgebraIso (R:=R) (S:=Truncated R 3) (T:=zeroEnd (semiFree1 R)) (zeroEndPresentation1 R)
  haveI : IsIso e.hom.hom := inferInstanceAs (IsIso ((forgetAlgebra R).map e.hom))
  haveI : QuasiIso (endInclusion (semiFree1 R)).hom := endInclusion1_quasiIso R
  change QuasiIso (e.hom.hom ≫ (endInclusion (semiFree1 R)).hom)
  exact DGAlgebra.quasiIso_comp _ _

theorem koszulDualFormality2_quasiIso (R : Type) [CommRing R] [Nontrivial R] :
    QuasiIso (koszulDualFormality2 R).hom := by
  let e := constantAlgebraIso (R:=R) (S:=Truncated R 4) (T:=zeroEnd (semiFree2 R)) (zeroEndPresentation2 R)
  haveI : IsIso e.hom.hom := inferInstanceAs (IsIso ((forgetAlgebra R).map e.hom))
  haveI : QuasiIso (endInclusion (semiFree2 R)).hom := endInclusion2_quasiIso R
  change QuasiIso (e.hom.hom ≫ (endInclusion (semiFree2 R)).hom)
  exact DGAlgebra.quasiIso_comp _ _

end
end MaoLuKoszulDual
