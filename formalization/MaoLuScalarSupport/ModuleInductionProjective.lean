import MaoLuScalarSupport.ModuleInductionHomNaturality
import MaoLuTensorSupport.ModuleKFlat
import DGAlgebra.ModuleKResolving
import MaoLuTensorSupport.RelativeTensorQuasiIso

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

theorem restrictScalars_moduleAcyclic_iff (u : A ⟶ B) (N : LeftModule B) :
    moduleAcyclic A ((toModuleHomotopy A).obj ((restrictScalars u).obj N)) ↔
      moduleAcyclic B ((toModuleHomotopy B).obj N) :=
  (moduleAcyclic_iff_underlying _).trans (moduleAcyclic_iff_underlying _).symm

theorem isKProjective_inductionModule (u : A ⟶ B) (P : LeftModule A) (hP : IsKProjective P) :
    IsKProjective ((inductionModuleFunctor u).obj P) := by
  intro N hN
  exact complexAcyclic_of_iso (inductionHomComplexIso u P N).symm
    (hP ((restrictScalars u).obj N) ((restrictScalars_moduleAcyclic_iff u N).2 hN))

theorem inductionModule_acyclic_of_rightKFlat (u : A ⟶ B) (hu : IsRightKFlat (inductionRightModule u))
    (M : LeftModule A) (hM : M.X.Acyclic) : ((inductionModuleFunctor u).obj M).X.Acyclic :=
  hu M hM

theorem isKInjective_restrictScalars_of_rightKFlat (u : A ⟶ B) (hu : IsRightKFlat (inductionRightModule u))
    (N : LeftModule B) (hN : IsKInjective N) : IsKInjective ((restrictScalars u).obj N) := by
  intro M hM
  exact complexAcyclic_of_iso (inductionHomComplexIso u M N)
    (hN ((inductionModuleFunctor u).obj M)
      ((moduleAcyclic_iff_underlying _).2 (inductionModule_acyclic_of_rightKFlat u hu M
        ((moduleAcyclic_iff_underlying _).1 hM))))

theorem inductionModuleFunctor_quasiIso_of_rightKFlat (u : A ⟶ B)
    (hu : IsRightKFlat (inductionRightModule u)) {M N : LeftModule A} (f : M ⟶ N) (hf : IsQuasiIso f) :
    IsQuasiIso ((inductionModuleFunctor u).map f) := by
  change QuasiIso ((inductionModuleFunctor u).map f).hom
  rw [inductionModule_map_hom]
  exact relativeTensorCovariant_quasiIso (inductionRightModule u) hu f hf

end DGAlgebra
