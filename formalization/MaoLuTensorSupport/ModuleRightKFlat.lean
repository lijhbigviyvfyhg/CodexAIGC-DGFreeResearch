import MaoLuTensorSupport.ModuleKFlatResolution
import MaoLuTensorSupport.RelativeTensorRightCoproduct

universe u
open CategoryTheory HomologicalComplex Limits
open CategoryTheory.Pretriangulated
open scoped ZeroObject
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def homotopyTensorRightKernel (N : LeftModule A) : ObjectProperty (ModuleHomotopyCategory (oppositeAlgebra A)) :=
  (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).inverseImage
    (relativeTensorOppositeDGFunctor N).toHomotopy

theorem homotopyTensorRightKernel_iff (N : LeftModule A) (M : LeftModule (oppositeAlgebra A)) :
    homotopyTensorRightKernel N ((toModuleHomotopy (oppositeAlgebra A)).obj M) ↔
      (relativeTensor ((rightModuleOppositeEquivalence A).inverse.obj M) N).Acyclic :=
  HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt _

instance homotopyTensorRightKernel_isoClosed (N : LeftModule A) :
    (homotopyTensorRightKernel N).IsClosedUnderIsomorphisms := by
  dsimp only [homotopyTensorRightKernel]
  infer_instance

instance homotopyTensorRightKernel_shift (N : LeftModule A) :
    (homotopyTensorRightKernel N).IsStableUnderShift ℤ :=
  ⟨fun n => ⟨by
    intro P hP
    exact (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).prop_of_iso
      ((((relativeTensorOppositeDGFunctor N).toHomotopy).commShiftIso n).symm.app P)
      ((HomotopyCategory.subcategoryAcyclic (ModuleCat R)).le_shift n _ hP)⟩⟩

instance homotopyTensorRightKernel_triangulated (N : LeftModule A) :
    (homotopyTensorRightKernel N).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _,
    (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).prop_of_isZero
      ((relativeTensorOppositeDGFunctor N).toHomotopy.map_isZero (isZero_zero _))⟩
  toIsStableUnderShift := homotopyTensorRightKernel_shift N
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ =>
    (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).ext_of_isTriangulatedClosed₂
      ((relativeTensorOppositeDGFunctor N).toHomotopy.mapTriangle.obj T)
      ((relativeTensorOppositeDGFunctor N).toHomotopy.map_distinguished T hT) h₁ h₃)

theorem homotopyTensorRightKernel_coproduct (N : LeftModule A) {S : Type u}
    (M : S → LeftModule (oppositeAlgebra A))
    (hM : ∀ s, homotopyTensorRightKernel N ((toModuleHomotopy (oppositeAlgebra A)).obj (M s))) :
    homotopyTensorRightKernel N ((toModuleHomotopy (oppositeAlgebra A)).obj (moduleCoproduct M)) := by
  apply (homotopyTensorRightKernel_iff N _).2
  let F := (relativeTensorOppositeDGFunctor N).toFunctor
  let e : F.obj (moduleCoproduct M) ≅ ∐ (fun s => F.obj (M s)) :=
    F.mapIso ((moduleCoproductIsColimit M).coconePointUniqueUpToIso (coproductIsCoproduct M)) ≪≫
      PreservesCoproduct.iso F M
  exact complexAcyclic_of_iso e (complexAcyclic_coproduct (fun s => F.obj (M s))
    (fun s => (homotopyTensorRightKernel_iff N (M s)).1 (hM s)))

theorem homotopyTensorRightKernel_regular (N : LeftModule A) (hN : N.X.Acyclic) :
    homotopyTensorRightKernel N ((toModuleHomotopy (oppositeAlgebra A)).obj
      (regularModule (oppositeAlgebra A))) := by
  apply (homotopyTensorRightKernel_iff N _).2
  let E := rightModuleOppositeEquivalence A
  let e : E.inverse.obj (regularModule (oppositeAlgebra A)) ≅ rightRegularModule A :=
    E.inverse.mapIso (rightRegularModuleOppositeIso A).symm ≪≫ (E.unitIso.app (rightRegularModule A)).symm
  exact complexAcyclic_of_iso (((relativeTensorFunctor A).flip.obj N).mapIso e ≪≫
    regularRelativeTensorIso N) hN

theorem isRightKFlat_inverse_of_projective (P : LeftModule (oppositeAlgebra A)) (hP : IsKProjective P) :
    IsRightKFlat ((rightModuleOppositeEquivalence A).inverse.obj P) := by
  intro N hN
  apply (homotopyTensorRightKernel_iff N P).1
  apply ModuleProjectiveGeneration.projective (homotopyTensorRightKernel N) ?_
    (homotopyTensorRightKernel_regular N hN) P hP
  intro S M hM
  exact homotopyTensorRightKernel_coproduct N M hM

theorem isRightKFlat_of_projective_opposite (M : RightModule A)
    (hM : IsKProjective ((rightModuleToOpposite A).obj M)) : IsRightKFlat M := by
  intro N hN
  exact complexAcyclic_of_iso
    (((relativeTensorFunctor A).flip.obj N).mapIso ((rightModuleOppositeEquivalence A).unitIso.app M))
    (isRightKFlat_inverse_of_projective _ hM N hN)

end DGAlgebra
