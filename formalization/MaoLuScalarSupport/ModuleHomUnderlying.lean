import MaoLuDGSupport.LinearHomComplex
import DGAlgebra.ModuleHomFunctor
import Mathlib.Algebra.Homology.HomologicalComplexLimits

universe u
open CategoryTheory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleHomComplexInclusion (M N : LeftModule A) :
    moduleHomComplex M N ⟶ linearHomComplex M.X N.X where
  f n := ModuleCat.ofHom (aLinearCochains M N n).subtype
  comm' _ _ _ := rfl

theorem moduleHomComplexInclusion_f_injective (M N : LeftModule A) (n : ℤ) :
    Function.Injective ((moduleHomComplexInclusion M N).f n) := Subtype.val_injective

instance moduleHomComplexInclusion_f_mono (M N : LeftModule A) (n : ℤ) :
    Mono ((moduleHomComplexInclusion M N).f n) :=
  (ModuleCat.mono_iff_injective _).2 (moduleHomComplexInclusion_f_injective M N n)

@[reassoc]
theorem moduleHomComplexInclusion_precomp {M M' : LeftModule A} (f : M' ⟶ M)
    (N : LeftModule A) :
    moduleHomPrecomp f N ≫ moduleHomComplexInclusion M' N =
      moduleHomComplexInclusion M N ≫ linearHomPrecomp f.hom N.X := rfl

@[reassoc]
theorem moduleHomComplexInclusion_postcomp (M : LeftModule A) {N N' : LeftModule A}
    (f : N ⟶ N') :
    moduleHomPostcomp M f ≫ moduleHomComplexInclusion M N' =
      moduleHomComplexInclusion M N ≫ linearHomPostcomp M.X f.hom := rfl

end DGAlgebra
