import MaoLuTensorSupport

namespace MaoLuDerivedTensor
open CategoryTheory HomologicalComplex DGAlgebra Limits
open CategoryTheory.Pretriangulated
open scoped ZeroObject
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

def dgKernel (F : ModuleDGFunctor A) : ObjectProperty (ModuleHomotopyCategory A) :=
  (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).inverseImage F.toHomotopy

theorem dgKernel_iff (F : ModuleDGFunctor A) (M : LeftModule A) :
    dgKernel F ((toModuleHomotopy A).obj M) ↔ (F.toFunctor.obj M).Acyclic :=
  HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt _

instance dgKernel_isoClosed (F : ModuleDGFunctor A) :
    (dgKernel F).IsClosedUnderIsomorphisms := by
  dsimp only [dgKernel]
  infer_instance

instance dgKernel_shift (F : ModuleDGFunctor A) : (dgKernel F).IsStableUnderShift ℤ :=
  ⟨fun n => ⟨by
    intro P hP
    exact (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).prop_of_iso
      ((F.toHomotopy.commShiftIso n).symm.app P)
      ((HomotopyCategory.subcategoryAcyclic (ModuleCat R)).le_shift n _ hP)⟩⟩

instance dgKernel_triangulated (F : ModuleDGFunctor A) : (dgKernel F).IsTriangulated where
  exists_zero := ⟨0,isZero_zero _,
    (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).prop_of_isZero
      (F.toHomotopy.map_isZero (isZero_zero _))⟩
  toIsStableUnderShift := dgKernel_shift F
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ =>
    (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).ext_of_isTriangulatedClosed₂
      (F.toHomotopy.mapTriangle.obj T) (F.toHomotopy.map_distinguished T hT) h₁ h₃)

theorem dgKernel_coproduct (F : ModuleDGFunctor A) {S : Type u}
    [PreservesColimitsOfShape (Discrete S) F.toFunctor] (M : S → LeftModule A)
    (hM : ∀ s, dgKernel F ((toModuleHomotopy A).obj (M s))) :
    dgKernel F ((toModuleHomotopy A).obj (moduleCoproduct M)) := by
  apply (dgKernel_iff F _).2
  let e : F.toFunctor.obj (moduleCoproduct M) ≅ ∐ (fun s => F.toFunctor.obj (M s)) :=
    F.toFunctor.mapIso ((moduleCoproductIsColimit M).coconePointUniqueUpToIso (coproductIsCoproduct M)) ≪≫
      PreservesCoproduct.iso F.toFunctor M
  exact complexAcyclic_of_iso e (complexAcyclic_coproduct (fun s => F.toFunctor.obj (M s))
    (fun s => (dgKernel_iff F (M s)).1 (hM s)))

theorem dgFunctor_acyclic_of_projective (F : ModuleDGFunctor A)
    [∀ S : Type u, PreservesColimitsOfShape (Discrete S) F.toFunctor]
    (hregular : (F.toFunctor.obj (regularModule A)).Acyclic)
    (P : LeftModule A) (hP : IsKProjective P) : (F.toFunctor.obj P).Acyclic := by
  apply (dgKernel_iff F P).1
  apply ModuleProjectiveGeneration.projective (dgKernel F) ?_
    ((dgKernel_iff F _).2 hregular) P hP
  intro S M hM
  exact dgKernel_coproduct F M hM

end
end MaoLuDerivedTensor
