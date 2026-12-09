import MaoLuKoszulEvaluation.HomotopyUnitModels

namespace MaoLuKoszulEvaluation
open CategoryTheory DGAlgebra MaoLuDual MaoLuKoszulGenerators
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem homotopyRegularUnit_localized_isIso (P : Bimod B A)
    (hP : IsQuasiIso (rightActionUnit P)) :
    IsIso ((homotopyToDerived A).map ((bimoduleTensorHomotopyAdjunction P).unit.app
      ((toModuleHomotopy A).obj (regularModule A)))) := by
  apply (homotopyUnits_isIso_iff P _).1
  exact (strictToHomotopyDerived_map_isIso_iff A _).2 (strictRegularHomUnit_quasiIso P hP)

/-- The projective and injective section comparisons are included explicitly.
Strict computation is used only at a proved K-projective input. -/
theorem derivedUnit_isIso_of_projective (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P)) (M : ModuleHomotopyCategory A)
    (hM : homotopyKProjective A M)
    (hunit : IsIso ((homotopyToDerived A).map
      ((bimoduleTensorHomotopyAdjunction P).unit.app M))) :
    IsIso ((derivedBimoduleAdjunction P).unit.app ((homotopyToDerived A).obj M)) := by
  let X := (homotopyToDerived A).obj M
  let S := (projectiveDerivedSection A).obj X
  let τ := Functor.whiskerRight (bimoduleTensorHomotopyAdjunction P).unit (homotopyToDerived A)
  letI := projectiveDerivedSectionCounit_isIso A M hM
  have hS : IsIso ((homotopyToDerived A).map ((bimoduleTensorHomotopyAdjunction P).unit.app S)) :=
    (NatTrans.isIso_app_iff_of_iso τ (asIso ((projectiveDerivedSectionAdjunction A).counit.app M))).2 hunit
  have hI : IsIso ((homotopyToDerived A).map ((bimoduleHomHomotopy P).map
      ((injectiveDerivedSectionAdjunction B).unit.app ((bimoduleTensorHomotopy P).obj S)))) :=
    homHomotopy_inverts_of_projective P hP _ (injectiveDerivedSectionUnit_quasiIso B _)
  letI := hS
  letI := hI
  change IsIso ((derivedBimoduleAdjunction P).unit.app X)
  rw [derivedBimoduleAdjunction, adjunctionOfNatIsoRight_unit,
    Adjunction.comp_unit_app, Adjunction.comp_unit_app, Functor.map_comp]
  infer_instance

theorem derivedRegularUnit_isIso (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (rightActionUnit P)) :
    IsIso ((derivedBimoduleAdjunction P).unit.app
      ((strictToHomotopyDerived A).obj (regularModule A))) :=
  derivedUnit_isIso_of_projective P hP ((toModuleHomotopy A).obj (regularModule A))
    ((isKProjective_iff _).1 (isKProjective_regularModule A))
    (homotopyRegularUnit_localized_isIso P hformality)

theorem moduleRegularUnit_isIso (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (rightActionUnit P)) :
    IsIso ((moduleTensorHomAdjunction P).unit.app ((toDerived A).obj (regularModule A))) := by
  have h : IsIso ((derivedBimoduleAdjunction P).unit.app
      ((derivedEquivalence A).functor.obj ((toDerived A).obj (regularModule A)))) :=
    (NatTrans.isIso_app_iff_of_iso (derivedBimoduleAdjunction P).unit
      ((derivedEquivalenceFunctorFactors A).app (regularModule A))).2
      (derivedRegularUnit_isIso P hP hformality)
  letI := h
  rw [moduleTensorHomAdjunction, Adjunction.comp_unit_app, Adjunction.comp_unit_app]
  infer_instance

instance moduleTensorHomAdjunction_commShift (P : Bimod B A) :
    (moduleTensorHomAdjunction P).CommShift ℤ := by
  unfold moduleTensorHomAdjunction
  infer_instance

end
end MaoLuKoszulEvaluation
