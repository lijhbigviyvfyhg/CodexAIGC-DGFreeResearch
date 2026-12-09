import MaoLuExactModels.CompactResolutionStage

namespace MaoLuExactModels
open CategoryTheory DGAlgebra MaoLuBimod MaoLuTiltingAction
noncomputable section
variable {k : Type} [Field k] (A : DGAlgebra.Algebra k)

theorem dpicUnderlying_resolution_stage_retract (x : MaoLuDerivedTensor.DPic A) :
    ∃ N : LeftModule A, ∃ n,
      ∃ j : modelObjectUnderlying A (dpicModelObject A x)⟶(toDerived A).obj (moduleResolutionStage N n).source,
      ∃ r : (toDerived A).obj (moduleResolutionStage N n).source⟶modelObjectUnderlying A (dpicModelObject A x),
        j≫r=𝟙 (modelObjectUnderlying A (dpicModelObject A x)) :=
  every_compact_derived_resolution_stage_retract A _ (dpicUnderlying_compact A x)

theorem twoSidedTilting_resolution_stage_retract (P : DerivedBimodule A A)
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting A P) :
    ∃ N : LeftModule A, ∃ n,
      ∃ j : (derivedForgetRightAction A A).obj P⟶(toDerived A).obj (moduleResolutionStage N n).source,
      ∃ r : (toDerived A).obj (moduleResolutionStage N n).source⟶(derivedForgetRightAction A A).obj P,
        j≫r=𝟙 ((derivedForgetRightAction A A).obj P) :=
  every_compact_derived_resolution_stage_retract A _ (twoSidedTilting_left_compact A P hP)

theorem regular_resolution_stage_retract :
    ∃ n, ∃ j : (toDerived A).obj (regularModule A)⟶(toDerived A).obj (moduleResolutionStage (regularModule A) n).source,
      j≫(toDerived A).map (moduleResolutionStage (regularModule A) n).augmentation=
        𝟙 ((toDerived A).obj (regularModule A)) :=
  compact_derived_resolution_stage_retract A _ (regularDerived_compact A)

end
end MaoLuExactModels
