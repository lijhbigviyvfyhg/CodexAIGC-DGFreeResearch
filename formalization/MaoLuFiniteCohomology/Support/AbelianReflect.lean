import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

universe u₁ u₂ v₁ v₂
open CategoryTheory Limits
noncomputable section
namespace DGAlgebra

def abelianOfExactReflectsIso {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [Preadditive C] [HasKernels C] [HasCokernels C] [HasFiniteProducts C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesLimitsOfShape WalkingParallelPair F]
    [PreservesColimitsOfShape WalkingParallelPair F]
    [F.ReflectsIsomorphisms] : Abelian C := by
  letI : ∀ {X Y : C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    let e := Abelian.PreservesCoimageImageComparison.iso F f
    letI : IsIso (F.map (Abelian.coimageImageComparison f)) :=
      (Arrow.isIso_iff_isIso_of_isIso e.hom).2 inferInstance
    exact isIso_of_reflects_iso (Abelian.coimageImageComparison f) F
  exact Abelian.ofCoimageImageComparisonIsIso

end DGAlgebra
