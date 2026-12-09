import MaoLuKoszulPerfect.HomogeneousComposition
import MaoLuKoszulBidual.BidualNaturality
import MaoLuKoszulShift.ConeCochains
import MaoLuScalarSupport.ModuleRestrictionCochain

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def doubleHomogeneous (M : Bimod A B) {N N' : LeftModule A} {k : ℤ}
    (f : aLinearCochains N N' k) :
    aLinearCochains (strictDoubleHomModule M N) (strictDoubleHomModule M N') k :=
  ⟨(homOpPrecompHomogeneous (oppositeBimodule M) (homOpPrecompHomogeneous M f)).val,
    (homOpPrecompHomogeneous (oppositeBimodule M) (homOpPrecompHomogeneous M f)).property.restrictScalars
      (oppositeInvolution A).inv⟩

theorem doubleHomogeneous_add (M : Bimod A B) {N N' : LeftModule A} {k : ℤ}
    (f g : aLinearCochains N N' k) :
    doubleHomogeneous M (f+g) = doubleHomogeneous M f + doubleHomogeneous M g := by
  apply Subtype.ext
  change (homOpPrecompHomogeneous (oppositeBimodule M) (homOpPrecompHomogeneous M (f+g))).val = _
  rw [homogeneousPrecomp_add,homogeneousPrecomp_add]
  rfl

theorem doubleHomogeneous_smul (M : Bimod A B) {N N' : LeftModule A} {k : ℤ}
    (r : R) (f : aLinearCochains N N' k) :
    doubleHomogeneous M (r • f) = r • doubleHomogeneous M f := by
  apply Subtype.ext
  change (homOpPrecompHomogeneous (oppositeBimodule M) (homOpPrecompHomogeneous M (r • f))).val = _
  rw [homogeneousPrecomp_smul,homogeneousPrecomp_smul]
  rfl

theorem doubleHomogeneous_ofHom (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    (doubleHomogeneous M (strictMapToModuleCocycle f).val).val =
      Cochain.ofHom ((strictDoubleHomFunctor M).map f).hom := by
  change (homOpPrecompHomogeneous (oppositeBimodule M)
    (homOpPrecompHomogeneous M (strictMapToModuleCocycle f).val)).val = _
  rw [MaoLuKoszulShift.homOpPrecompHomogeneous_ofHom,MaoLuKoszulShift.homOpPrecompHomogeneous_ofHom]
  rfl

end
end MaoLuKoszulPerfect
