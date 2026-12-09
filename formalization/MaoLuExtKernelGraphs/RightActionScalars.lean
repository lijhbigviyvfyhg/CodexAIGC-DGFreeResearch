import MaoLuFullEvaluation

namespace MaoLuExtKernelGraphs
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {A B : DGAlgebra.Algebra R}

/-- The actual degree-zero right operator is closed because the constant
source differential vanishes. No projectivity of the output is assumed. -/
def rightScalarCocycle (P : Bimod A (constantAlgebra (R := R) S)) (s : S) :
    moduleCycles (InternalBimodule.toLeftModule P) (InternalBimodule.toLeftModule P) 0 := by
  refine ⟨(bimoduleRightActionCurry P).f 0 (scalarElement s), ?_⟩
  have h := congrArg (fun f => f (scalarElement (R := R) s)) ((bimoduleRightActionCurry P).comm 0 1)
  change moduleHomDifferential _ _ 0 1 ((bimoduleRightActionCurry P).f 0 (scalarElement s)) =
    (bimoduleRightActionCurry P).f 1 (0 : (constantAlgebra (R := R) S).X.X 1) at h
  exact h.trans (map_zero _)

def rightScalarModuleMap (P : Bimod A (constantAlgebra (R := R) S)) (s : S) :
    InternalBimodule.toLeftModule P ⟶ InternalBimodule.toLeftModule P :=
  moduleCocycleToStrictMap (rightScalarCocycle P s)

theorem rightScalarModuleMap_cochain (P : Bimod A (constantAlgebra (R := R) S)) (s : S) :
    CochainComplex.HomComplex.Cochain.ofHom (rightScalarModuleMap P s).hom =
      ((bimoduleRightActionCurry P).f 0 (scalarElement s)).val :=
  moduleCocycleToStrictMap_cochain _ _ (rightScalarCocycle P s)

theorem rightScalarModuleMap_cocycle (P : Bimod A (constantAlgebra (R := R) S)) (s : S) :
    strictMapToModuleCocycle (rightScalarModuleMap P s) = rightScalarCocycle P s :=
  (strictMapEquivModuleCocycle _ _).apply_symm_apply _

theorem rightScalarModuleMap_zero (P : Bimod A (constantAlgebra (R := R) S)) :
    rightScalarModuleMap P (0 : S) = 0 := by
  apply Mod_.hom_ext
  apply CochainComplex.HomComplex.Cochain.ofHom_injective
  rw [rightScalarModuleMap_cochain, leftModule_zero_hom, CochainComplex.HomComplex.Cochain.ofHom_zero]
  change ((bimoduleRightActionCurry P).f 0 (0 : (constantAlgebra (R := R) S).X.X 0)).val = 0
  rw [map_zero]
  rfl

theorem dgFunctor_rightScalar (F : ModuleDGFunctorToModule A B)
    (P : Bimod A (constantAlgebra (R := R) S)) (s : S) :
    F.toFunctor.map (rightScalarModuleMap P s) = rightScalarModuleMap (F.bimoduleObj P) s := by
  apply (strictMapEquivModuleCocycle _ _).injective
  apply Subtype.ext
  change (strictMapToModuleCocycle (F.toFunctor.map (rightScalarModuleMap P s))).val =
    (strictMapToModuleCocycle (rightScalarModuleMap (F.bimoduleObj P) s)).val
  rw [← F.map_ofHom, rightScalarModuleMap_cocycle, rightScalarModuleMap_cocycle]
  change F.map ((bimoduleRightActionCurry P).f 0 (scalarElement s)) =
    (bimoduleRightActionCurry (F.bimoduleObj P)).f 0 (scalarElement s)
  rw [F.bimoduleObj_rightActionCurry P]
  rfl

end
end MaoLuExtKernelGraphs
