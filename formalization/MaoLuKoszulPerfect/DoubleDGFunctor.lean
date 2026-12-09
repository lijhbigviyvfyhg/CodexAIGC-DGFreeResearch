import MaoLuKoszulPerfect.DoubleComposition
import MaoLuDGSupport.ModuleDGFunctor

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- The actual full-action double Hom functor, enriched on every signed
homogeneous cochain and then forgotten to its underlying complex. -/
def doubleHomDGFunctor (M : Bimod A B) : ModuleDGFunctor A where
  toFunctor := strictDoubleHomFunctor M ⋙ forgetModule A
  mapCochain N N' k := {
    toFun := fun f => (doubleHomogeneous M f).val
    map_add' := fun f g => congrArg Subtype.val (doubleHomogeneous_add M f g)
    map_smul' := fun r f => congrArg Subtype.val (doubleHomogeneous_smul M r f) }
  map_ofHom := doubleHomogeneous_ofHom M
  map_comp f g h := congrArg Subtype.val (doubleHomogeneous_comp M f g h)
  map_differential f := congrArg Subtype.val (doubleHomogeneous_d M f)

def underlyingDGFunctor (A : DGAlgebra.Algebra R) : ModuleDGFunctor A where
  toFunctor := forgetModule A
  mapCochain N N' k := (aLinearCochains N N' k).subtype
  map_ofHom _ := rfl
  map_comp _ _ _ := rfl
  map_differential _ := rfl

end
end MaoLuKoszulPerfect
