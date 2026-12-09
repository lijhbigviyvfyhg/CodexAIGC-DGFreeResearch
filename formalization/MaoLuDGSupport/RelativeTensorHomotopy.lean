import MaoLuDGSupport.RelativeTensorCochain
import MaoLuDGSupport.RightModuleHomotopy

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem RightModuleHomotopic.relativeTensor {M M' : RightModule A} {f g : M ⟶ M'}
    (h : RightModuleHomotopic f g) (N : LeftModule A) :
    Nonempty (Homotopy (relativeTensorMap f (𝟙 N)) (relativeTensorMap g (𝟙 N))) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨(Cochain.equivHomotopy _ _).symm ⟨relativeTensorRightCochain s N, ?_⟩⟩
  have hδ : moduleHomDifferential _ _ (-1) 0 s =
      (strictMapToModuleCocycle ((rightModuleToOpposite A).map f)).val -
        (strictMapToModuleCocycle ((rightModuleToOpposite A).map g)).val := Subtype.ext hs
  have hd : δ (-1) 0 (relativeTensorRightCochain s N) =
      relativeTensorRightCochain (moduleHomDifferential _ _ (-1) 0 s) N := by
    simpa using relativeTensorRightCochain_differential s N
  rw [hd, hδ]
  have hadd := relativeTensorRightCochain_add
    ((strictMapToModuleCocycle ((rightModuleToOpposite A).map f)).val -
      (strictMapToModuleCocycle ((rightModuleToOpposite A).map g)).val)
    (strictMapToModuleCocycle ((rightModuleToOpposite A).map g)).val N
  rw [sub_add_cancel, relativeTensorRightCochain_ofHom, relativeTensorRightCochain_ofHom] at hadd
  exact hadd

theorem ModuleHomotopic.relativeTensor (M : RightModule A) {N N' : LeftModule A}
    {f g : N ⟶ N'} (h : ModuleHomotopic f g) :
    Nonempty (Homotopy (relativeTensorMap (𝟙 M) f) (relativeTensorMap (𝟙 M) g)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨(Cochain.equivHomotopy _ _).symm ⟨relativeTensorLeftCochain M s, ?_⟩⟩
  have hδ : moduleHomDifferential _ _ (-1) 0 s =
      (strictMapToModuleCocycle f).val - (strictMapToModuleCocycle g).val := Subtype.ext hs
  have hd : δ (-1) 0 (relativeTensorLeftCochain M s) =
      relativeTensorLeftCochain M (moduleHomDifferential _ _ (-1) 0 s) := by
    simpa using relativeTensorLeftCochain_differential M s
  rw [hd, hδ]
  have hadd := relativeTensorLeftCochain_add M
    ((strictMapToModuleCocycle f).val - (strictMapToModuleCocycle g).val)
    (strictMapToModuleCocycle g).val
  rw [sub_add_cancel, relativeTensorLeftCochain_ofHom, relativeTensorLeftCochain_ofHom] at hadd
  exact hadd

end DGAlgebra
