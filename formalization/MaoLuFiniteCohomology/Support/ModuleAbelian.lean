import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import MaoLuFiniteCohomology.Support.ModuleColimits
import MaoLuFiniteCohomology.Support.AbelianReflect
import DGAlgebra.ModuleLinear
import DGAlgebra.ModuleAdditive
import DGAlgebra.ModuleTransport

universe u v
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [Mon_Class A]

instance forget_reflectsIsomorphisms : (Mod_.forget A : Mod_ C A ⥤ C).ReflectsIsomorphisms where
  reflects {M N} f := by
    intro hf
    letI : IsIso f.hom := hf
    letI : IsMod_Hom A (asIso f.hom).hom := by
      change IsMod_Hom A f.hom
      exact Mod_.Hom.isMod_Hom f
    let e : M ≅ N := isoOfUnderlyingIso (M := M) (N := N) (asIso f.hom)
    have he : e.hom = f := by
      apply Mod_.hom_ext
      rfl
    rw [← he]
    infer_instance

end DGAlgebra.InternalModule
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

instance leftModuleAbelian : Abelian (LeftModule A) :=
  abelianOfExactReflectsIso (forgetModule A)

end DGAlgebra
