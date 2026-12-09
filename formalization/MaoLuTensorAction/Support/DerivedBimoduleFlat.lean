import MaoLuTensorAction.Support.DerivedBimoduleComputation
import MaoLuTensorSupport.RelativeTensorFlatMap
import MaoLuTensorSupport.ModuleKFlatResolution

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

theorem bimoduleTensorHomotopy_quasiIso_of_left_flat (p : Bimod B A) {M N : ModuleHomotopyCategory A}
    (f : M ⟶ N) (hf : homotopyQuasiIsomorphisms A f) (hM : IsKFlat M.as) (hN : IsKFlat N.as) :
    homotopyQuasiIsomorphisms B ((bimoduleTensorHomotopy p).map f) := by
  rcases M with ⟨M⟩
  rcases N with ⟨N⟩
  obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
  apply (toModuleHomotopy_mem_quasiIso_iff B ((bimoduleTensorModuleFunctor p).map f)).2
  change QuasiIso ((bimoduleTensorModuleFunctor p).map f).hom
  rw [bimoduleTensor_map_hom p f]
  letI := HasDerivedCategory.standard (ModuleCat.{u} R)
  exact relativeTensorMap_quasiIso_of_left_flat (𝟙 (bimoduleRightModule p)) f
    (by change QuasiIso (𝟙 p.X); infer_instance)
    ((toModuleHomotopy_mem_quasiIso_iff A f).1 hf) hM hN

theorem derivedBimoduleTensorCounit_isIso_of_flat (p : Bimod B A) (M : ModuleHomotopyCategory A)
    (hM : IsKFlat M.as) : IsIso ((derivedBimoduleTensorCounit p).app M) := by
  rw [derivedBimoduleTensorCounit_app]
  apply (homotopyToDerived_map_isIso_iff B _).2
  apply bimoduleTensorHomotopy_quasiIso_of_left_flat p _ (projectiveDerivedSectionCounit_quasiIso A M)
  · exact isKProjective_isKFlat _ ((isKProjective_iff _).2
      (projectiveDerivedSection_projective A ((homotopyToDerived A).obj M)))
  · exact hM

def derivedBimoduleTensorFlatIso (p : Bimod B A) (M : LeftModule A) (hM : IsKFlat M) :
    (derivedBimoduleTensor p).obj ((strictToHomotopyDerived A).obj M) ≅
      (strictToHomotopyDerived B).obj ((bimoduleTensorModuleFunctor p).obj M) := by
  letI := derivedBimoduleTensorCounit_isIso_of_flat p ((toModuleHomotopy A).obj M) hM
  exact asIso ((derivedBimoduleTensorCounit p).app ((toModuleHomotopy A).obj M))

def derivedBimoduleTensorFlatResolutionIso (p : Bimod B A) {P M : LeftModule A} (q : P ⟶ M)
    (hq : IsQuasiIso q) (hP : IsKFlat P) :
    (derivedBimoduleTensor p).obj ((strictToHomotopyDerived A).obj M) ≅
      (strictToHomotopyDerived B).obj ((bimoduleTensorModuleFunctor p).obj P) := by
  letI : IsIso ((strictToHomotopyDerived A).map q) :=
    Localization.inverts (homotopyToDerived A) (homotopyQuasiIsomorphisms A)
      ((toModuleHomotopy A).map q) ((toModuleHomotopy_mem_quasiIso_iff A q).2 hq)
  exact (derivedBimoduleTensor p).mapIso (asIso ((strictToHomotopyDerived A).map q)).symm ≪≫
    derivedBimoduleTensorFlatIso p P hP

end DGAlgebra
