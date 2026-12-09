import MaoLuTensorSupport.ComplexHomotopyProducts
import MaoLuDGSupport.ModuleDGFunctorHomotopy

universe u
open CategoryTheory Limits
noncomputable section
namespace DGAlgebra.ModuleDGFunctor
variable {R : Type u} [CommRing R] {A : Algebra R} (F : ModuleDGFunctor A) (S : Type u)
  [PreservesColimitsOfShape (Discrete S) F.toFunctor]

instance toHomotopy_preservesCoproduct (X : S → ModuleHomotopyCategory A) :
    PreservesColimit (Discrete.functor X) F.toHomotopy := by
  let M (s : S) : LeftModule A := (X s).as
  refine preservesColimit_of_preserves_colimit_cocone (homotopyModuleCoproductIsColimit M) ?_
  refine (isColimitMapCoconeCofanMkEquiv F.toHomotopy _
    (fun s => (toModuleHomotopy A).map (moduleCoproductι M s))).symm ?_
  exact isColimitCofanMkObjOfIsColimit
    (F.toFunctor ⋙ HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)) M
      (moduleCoproductι M) (moduleCoproductIsColimit M)

instance toHomotopy_preservesCoproductsOfShape :
    PreservesColimitsOfShape (Discrete S) F.toHomotopy :=
  preservesColimitsOfShape_of_discrete _

end DGAlgebra.ModuleDGFunctor
