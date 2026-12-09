import MaoLuBimoduleBidual.Support.BimoduleEnvelopingCochains
import MaoLuBimoduleBidual.Support.ModuleEndActionNaturality

/-! A DG functor transports both actions on the actual bimodule Hom complexes. -/

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra.ModuleDGFunctorToModule
variable {R : Type u} [CommRing R] {A B C : Algebra R} (F : ModuleDGFunctorToModule A B)

theorem bimoduleCochain_isALinear (P Q : Bimod A C) {n : ℤ}
    (f : aLinearCochains (InternalBimodule.envelopingModule P) (InternalBimodule.envelopingModule Q) n) :
    IsALinear (M := InternalBimodule.envelopingModule (F.bimoduleObj P))
      (N := InternalBimodule.envelopingModule (F.bimoduleObj Q))
      (F.map (bimoduleLeftCochainLinearMap P Q n f)).val := by
  let fa := bimoduleLeftCochainLinearMap P Q n f
  apply (isALinear_bimoduleEnveloping_iff (F.bimoduleObj P) (F.bimoduleObj Q) _).2
  refine ⟨(F.map fa).property, ?_⟩
  apply (isEndActionLinear_iff_isALinear_opposite (P := F.bimoduleObj P)
    (Q := F.bimoduleObj Q) (F.map fa)).1
  have hf := F.isEndActionLinear_map (bimoduleRightActionEndHom P) (bimoduleRightActionEndHom Q) fa
    (bimoduleLeftCochainLinearMap_isEndActionLinear P Q f)
  have hP : (bimoduleRightActionEndHom (F.bimoduleObj P)).hom =
      (bimoduleRightActionEndHom P ≫ F.endAlgebraMap (InternalBimodule.toLeftModule P)).hom :=
    F.bimoduleObj_rightActionCurry P
  have hQ : (bimoduleRightActionEndHom (F.bimoduleObj Q)).hom =
      (bimoduleRightActionEndHom Q ≫ F.endAlgebraMap (InternalBimodule.toLeftModule Q)).hom :=
    F.bimoduleObj_rightActionCurry Q
  intro i t h c
  change moduleCochainComp ((bimoduleRightActionEndHom (F.bimoduleObj P)).hom.f i c) (F.map fa) h =
    (n * i).negOnePow • moduleCochainComp (F.map fa)
      ((bimoduleRightActionEndHom (F.bimoduleObj Q)).hom.f i c) (by omega)
  rw [hP, hQ]
  exact hf i t h c

def bimoduleCochainLinearMap (P Q : Bimod A C) (n : ℤ) :
    aLinearCochains (InternalBimodule.envelopingModule P) (InternalBimodule.envelopingModule Q) n →ₗ[R]
      aLinearCochains (InternalBimodule.envelopingModule (F.bimoduleObj P))
        (InternalBimodule.envelopingModule (F.bimoduleObj Q)) n :=
  (((aLinearCochains (F.toFunctor.obj (InternalBimodule.toLeftModule P))
      (F.toFunctor.obj (InternalBimodule.toLeftModule Q)) n).subtype).comp
        ((F.mapCochain _ _ n).comp (bimoduleLeftCochainLinearMap P Q n))).codRestrict
    (aLinearCochains (InternalBimodule.envelopingModule (F.bimoduleObj P))
      (InternalBimodule.envelopingModule (F.bimoduleObj Q)) n)
    (fun f => F.bimoduleCochain_isALinear P Q f)

theorem bimoduleCochainLinearMap_val (P Q : Bimod A C) {n : ℤ}
    (f : aLinearCochains (InternalBimodule.envelopingModule P) (InternalBimodule.envelopingModule Q) n) :
    (F.bimoduleCochainLinearMap P Q n f).val = (F.map (bimoduleLeftCochainLinearMap P Q n f)).val := rfl

theorem bimoduleCochainLinearMap_comp {P Q T : Bimod A C} {n m k : ℤ}
    (f : aLinearCochains (InternalBimodule.envelopingModule P) (InternalBimodule.envelopingModule Q) n)
    (g : aLinearCochains (InternalBimodule.envelopingModule Q) (InternalBimodule.envelopingModule T) m)
    (h : n + m = k) :
    F.bimoduleCochainLinearMap P T k (moduleCochainComp f g h) =
      moduleCochainComp (F.bimoduleCochainLinearMap P Q n f) (F.bimoduleCochainLinearMap Q T m g) h := by
  have hm := congrArg Subtype.val (F.map_comp (bimoduleLeftCochainLinearMap P Q n f)
    (bimoduleLeftCochainLinearMap Q T m g) h)
  apply Subtype.ext
  exact hm

theorem bimoduleCochainLinearMap_differential {P Q : Bimod A C} {n : ℤ}
    (f : aLinearCochains (InternalBimodule.envelopingModule P) (InternalBimodule.envelopingModule Q) n) :
    moduleHomDifferential _ _ n (n + 1) (F.bimoduleCochainLinearMap P Q n f) =
      F.bimoduleCochainLinearMap P Q (n + 1) (moduleHomDifferential _ _ n (n + 1) f) := by
  have hm := congrArg Subtype.val (F.map_differential (bimoduleLeftCochainLinearMap P Q n f))
  apply Subtype.ext
  exact hm

theorem bimoduleCochainLinearMap_ofHom {P Q : Bimod A C} (f : P ⟶ Q) :
    F.bimoduleCochainLinearMap P Q 0
        (strictMapToModuleCocycle ((InternalBimodule.toEnvelopingModule A C).map f)).val =
      (strictMapToModuleCocycle ((InternalBimodule.toEnvelopingModule B C).map (F.bimoduleMap f))).val := by
  have hm := congrArg Subtype.val (F.map_ofHom (bimoduleLeftMap f))
  apply Subtype.ext
  exact hm

end DGAlgebra.ModuleDGFunctorToModule
