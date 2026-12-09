import MaoLuResidueParameters

namespace MaoLuBimoduleBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual MaoLuKoszulPerfect
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- The proved double Hom cochains retain their full output A action. -/
def doubleModuleDGFunctor (M : Bimod A B) : ModuleDGFunctorToModule A A where
  toFunctor := strictDoubleHomFunctor M
  mapCochain N N' n := {
    toFun := doubleHomogeneous M
    map_add' := doubleHomogeneous_add M
    map_smul' := doubleHomogeneous_smul M }
  map_ofHom f := Subtype.ext (doubleHomogeneous_ofHom M f)
  map_comp f g h := doubleHomogeneous_comp M f g h
  map_differential f := doubleHomogeneous_d M f

theorem doubleModuleDGFunctor_map_val (M : Bimod A B)
    {N N' : LeftModule A} {n : ℤ} (f : aLinearCochains N N' n) :
    ((doubleModuleDGFunctor M).map f).val = (doubleHomDGFunctor M).map f := rfl

def bidualModuleDGTransformation (M : Bimod A B) :
    ModuleDGNatTrans (ModuleDGFunctorToModule.identity A) (doubleModuleDGFunctor M) where
  toNatTrans := {
    app := bidualEvaluation M
    naturality := fun {_ _} f => bidualEvaluation_naturality M f }
  naturality f := by
    apply Subtype.ext
    exact (bidualEvaluation_homogeneous_naturality M f).symm

theorem bidualModuleDGTransformation_app (M : Bimod A B) (N : LeftModule A) :
    (bidualModuleDGTransformation M).toNatTrans.app N = bidualEvaluation M N := rfl

end
end MaoLuBimoduleBidual
