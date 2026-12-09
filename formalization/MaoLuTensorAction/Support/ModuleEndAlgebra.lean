import MaoLuTensorAction.Support.EnrichedEndModule
import MaoLuTensorAction.Support.BimoduleRightAction
import MaoLuScalarSupport.ModuleEnrichedHomFunctor
import MaoLuScalarSupport.ModuleTensorUncurryNaturality

universe u
open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def moduleEndAlgebra (P : LeftModule A) : Algebra R :=
  enrichedEndMon (Complex.{u,u} R) P

def moduleEndHomFunctor (P : LeftModule A) : LeftModule A ⥤ LeftModule (moduleEndAlgebra P) :=
  enrichedEndHomFunctor (Complex.{u,u} R) P

def moduleEndHomForgetIso (P : LeftModule A) :
    moduleEndHomFunctor P ⋙ forgetModule (moduleEndAlgebra P) ≅ moduleHomCovariant P :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro N N' f
    change eHomWhiskerLeft (Complex.{u,u} R) P f ≫ 𝟙 _ = 𝟙 _ ≫ moduleHomPostcomp P f
    rw [Category.comp_id, Category.id_comp, moduleEnrichedHomWhiskerLeft])

theorem moduleTensorUncurry_eq_evaluation {P N : LeftModule A} {T : Complex.{u,u} R}
    (g : T ⟶ moduleHomComplex P N) :
    moduleTensorUncurry g = InternalModule.rightTensorMap (𝟙 P) g ≫ moduleHomEvaluation P N := by
  simpa only [Category.comp_id] using moduleTensorUncurry_precomp P g (𝟙 (moduleHomComplex P N))

theorem moduleTensorCurry_evaluation {P N : LeftModule A} {T : Complex.{u,u} R}
    (f : InternalModule.rightTensor P T ⟶ N) :
    InternalModule.rightTensorMap (𝟙 P) (moduleTensorCurry f) ≫ moduleHomEvaluation P N = f := by
  rw [← moduleTensorUncurry_eq_evaluation, moduleTensorUncurry_curry]

end DGAlgebra
