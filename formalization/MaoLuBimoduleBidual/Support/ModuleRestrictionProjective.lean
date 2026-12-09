import MaoLuBimoduleBidual.Support.ModuleCoinductionHomComplex
import MaoLuScalarSupport.ModuleInductionProjective

/-! Restriction of K-projectives when the restricted regular module is K-projective. -/

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

theorem coinductionModule_acyclic_of_regularKProjective (u : A ⟶ B)
    (hu : IsKProjective ((restrictScalars u).obj (regularModule B)))
    (M : LeftModule A) (hM : moduleAcyclic A ((toModuleHomotopy A).obj M)) :
    ((coinductionModuleFunctor u).obj M).X.Acyclic := hu M hM

theorem isKProjective_restrictScalars_of_regularKProjective (u : A ⟶ B)
    (hu : IsKProjective ((restrictScalars u).obj (regularModule B)))
    (P : LeftModule B) (hP : IsKProjective P) : IsKProjective ((restrictScalars u).obj P) := by
  intro N hN
  exact complexAcyclic_of_iso (coinductionHomComplexIso u P N).symm
    (hP ((coinductionModuleFunctor u).obj N)
      ((moduleAcyclic_iff_underlying _).2 (coinductionModule_acyclic_of_regularKProjective u hu N hN)))

end DGAlgebra
