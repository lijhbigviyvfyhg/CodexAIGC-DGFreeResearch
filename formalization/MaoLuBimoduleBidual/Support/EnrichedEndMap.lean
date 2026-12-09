import MaoLuTensorAction.Support.EnrichedEndModule
import MaoLuBimoduleBidual.Support.ModuleDGFunctorEnriched
import MaoLuBimoduleBidual.Support.ModuleEndActionComparison

/-! Enriched functors map endomorphism algebras and transport genuine extra right actions. -/

universe u v
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra

def enrichedEndMap (V : Type u) [Category.{v} V] [MonoidalCategory V]
    {S T : Type*} [EnrichedCategory V S] [EnrichedCategory V T]
    (F : EnrichedFunctor V S T) (X : S) : enrichedEndMon V X ⟶ enrichedEndMon V (F.obj X) :=
  Mon_.Hom.mk' (F.map X X) (F.map_id X) (F.map_comp X X X)

namespace ModuleDGFunctorToModule
variable {R : Type u} [CommRing R] {A B C : Algebra R} (F : ModuleDGFunctorToModule A B)

def endAlgebraMap (M : LeftModule A) : moduleEndAlgebra M ⟶ moduleEndAlgebra (F.toFunctor.obj M) :=
  enrichedEndMap (Complex.{u,u} R) F.toEnriched M

def bimoduleObj (P : Bimod A C) : Bimod B C :=
  moduleEndActionBimodule (F.toFunctor.obj (InternalBimodule.toLeftModule P))
    (bimoduleRightActionEndHom P ≫ F.endAlgebraMap (InternalBimodule.toLeftModule P))

theorem bimoduleObj_X (P : Bimod A C) :
    (F.bimoduleObj P).X = (F.toFunctor.obj (InternalBimodule.toLeftModule P)).X := rfl

theorem bimoduleObj_rightActionCurry (P : Bimod A C) :
    bimoduleRightActionCurry (F.bimoduleObj P) =
      (bimoduleRightActionEndHom P ≫ F.endAlgebraMap (InternalBimodule.toLeftModule P)).hom :=
  moduleEndActionBimodule_rightActionCurry _ _

end ModuleDGFunctorToModule
end DGAlgebra
