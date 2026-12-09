import MaoLuBimoduleBidual.Support.ModuleDGBimoduleCochains
import MaoLuBimoduleBidual.Support.BimoduleInverseEnvelopingCochain

/-! The actual DG lift retaining an arbitrary additional right algebra action. -/

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra.ModuleDGFunctorToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGFunctorToModule A B)

def bimoduleEnvelopingFunctor (C : Algebra R) :
    LeftModule (envelopingAlgebra A C) ⥤ LeftModule (envelopingAlgebra B C) :=
  (bimoduleEnvelopingEquivalence A C).inverse ⋙ F.bimoduleFunctor C ⋙
    (bimoduleEnvelopingEquivalence B C).functor

def bimoduleLift (C : Algebra R) :
    ModuleDGFunctorToModule (envelopingAlgebra A C) (envelopingAlgebra B C) where
  toFunctor := F.bimoduleEnvelopingFunctor C
  mapCochain M N n := (F.bimoduleCochainLinearMap
    ((bimoduleEnvelopingEquivalence A C).inverse.obj M)
    ((bimoduleEnvelopingEquivalence A C).inverse.obj N) n).comp (bimoduleInverseCochainLinearMap M N n)
  map_ofHom {M N} f := by
    have h := congrArg (F.bimoduleCochainLinearMap
      ((bimoduleEnvelopingEquivalence A C).inverse.obj M)
      ((bimoduleEnvelopingEquivalence A C).inverse.obj N) 0) (bimoduleInverseCochain_ofHom f)
    exact h.trans (F.bimoduleCochainLinearMap_ofHom ((bimoduleEnvelopingEquivalence A C).inverse.map f))
  map_comp {M N T} {n m k} f g h := by
    have hc := congrArg (F.bimoduleCochainLinearMap
      ((bimoduleEnvelopingEquivalence A C).inverse.obj M)
      ((bimoduleEnvelopingEquivalence A C).inverse.obj T) k) (bimoduleInverseCochain_comp f g h)
    exact hc.trans (F.bimoduleCochainLinearMap_comp (bimoduleInverseCochain f) (bimoduleInverseCochain g) h)
  map_differential {M N} {n} f := by
    have hc := congrArg (F.bimoduleCochainLinearMap
      ((bimoduleEnvelopingEquivalence A C).inverse.obj M)
      ((bimoduleEnvelopingEquivalence A C).inverse.obj N) (n + 1)) (bimoduleInverseCochain_differential f)
    exact (F.bimoduleCochainLinearMap_differential (bimoduleInverseCochain f)).trans hc

end DGAlgebra.ModuleDGFunctorToModule
