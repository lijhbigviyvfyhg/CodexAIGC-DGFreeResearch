import MaoLuTensorSupport.ModuleLTensor
import MaoLuTensorSupport.ModuleProjectiveCounit

universe u v
open CategoryTheory CategoryTheory.Functor
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)
variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

theorem derivedRelativeTensorCounit_app
    (M : ModuleHomotopyCategory (oppositeAlgebra A)) (N : ModuleHomotopyCategory A) :
    (derivedRelativeTensorCounit A).app (M, N) =
      (relativeTensorToDerived A).map
        ((projectiveDerivedSectionAdjunction (oppositeAlgebra A)).counit.app M,
          (projectiveDerivedSectionAdjunction A).counit.app N) := by
  change 𝟙 _ ≫ (relativeTensorToDerived A).map (_, _) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

theorem derivedRelativeTensorCounit_isIso_of_projective
    (M : ModuleHomotopyCategory (oppositeAlgebra A)) (N : ModuleHomotopyCategory A)
    (hM : homotopyKProjective (oppositeAlgebra A) M) (hN : homotopyKProjective A N) :
    IsIso ((derivedRelativeTensorCounit A).app (M, N)) := by
  letI := projectiveDerivedSectionCounit_isIso (oppositeAlgebra A) M hM
  letI := projectiveDerivedSectionCounit_isIso A N hN
  rw [derivedRelativeTensorCounit_app]
  let e := (asIso ((projectiveDerivedSectionAdjunction (oppositeAlgebra A)).counit.app M)).prod
    (asIso ((projectiveDerivedSectionAdjunction A).counit.app N))
  change IsIso ((relativeTensorToDerived A).map e.hom)
  infer_instance

def LTensorProjectiveIso
    (M : ModuleHomotopyCategory (oppositeAlgebra A)) (N : ModuleHomotopyCategory A)
    (hM : homotopyKProjective (oppositeAlgebra A) M) (hN : homotopyKProjective A N) :
    ((LTensor A).obj ((homotopyToDerived (oppositeAlgebra A)).obj M)).obj
        ((homotopyToDerived A).obj N) ≅ (relativeTensorToDerived A).obj (M, N) := by
  letI := derivedRelativeTensorCounit_isIso_of_projective A M N hM hN
  exact asIso ((derivedRelativeTensorCounit A).app (M, N))

end DGAlgebra
