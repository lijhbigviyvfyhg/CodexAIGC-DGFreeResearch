import MaoLuKoszulEvaluation

namespace MaoLuFullEvaluation
open CategoryTheory DGAlgebra MaoLuKoszulEvaluation
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem derivedUnit_isIso_iff_of_projective (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P)) (M : ModuleHomotopyCategory A)
    (hM : homotopyKProjective A M) :
    IsIso ((derivedBimoduleAdjunction P).unit.app ((homotopyToDerived A).obj M)) ↔
      IsIso ((homotopyToDerived A).map ((bimoduleTensorHomotopyAdjunction P).unit.app M)) := by
  constructor
  · intro h
    let X := (homotopyToDerived A).obj M
    let S := (projectiveDerivedSection A).obj X
    let τ := Functor.whiskerRight (bimoduleTensorHomotopyAdjunction P).unit (homotopyToDerived A)
    letI := projectiveDerivedSectionCounit_isIso A M hM
    have hI : IsIso ((homotopyToDerived A).map ((bimoduleHomHomotopy P).map
        ((injectiveDerivedSectionAdjunction B).unit.app ((bimoduleTensorHomotopy P).obj S)))) :=
      homHomotopy_inverts_of_projective P hP _ (injectiveDerivedSectionUnit_quasiIso B _)
    letI := hI
    rw [derivedBimoduleAdjunction, adjunctionOfNatIsoRight_unit,
      Adjunction.comp_unit_app, Adjunction.comp_unit_app, Functor.map_comp] at h
    simp only [Functor.associator_hom_app] at h
    let u := (homotopyToDerived A).map ((bimoduleTensorHomotopyAdjunction P).unit.app S)
    let v := (homotopyToDerived A).map ((bimoduleHomHomotopy P).map
      ((injectiveDerivedSectionAdjunction B).unit.app ((bimoduleTensorHomotopy P).obj S)))
    dsimp only [derivedBimoduleTensor, projectiveLeftDerived, Functor.comp_obj] at h
    simp only [Category.comp_id] at h
    change IsIso ((projectiveDerivedSectionAdjunction A).unit.app X ≫ (u ≫ v)) at h
    letI := h
    letI : IsIso (u ≫ v) := IsIso.of_isIso_comp_left ((projectiveDerivedSectionAdjunction A).unit.app X) (u ≫ v)
    have hu : IsIso u := IsIso.of_isIso_comp_right u v
    exact (NatTrans.isIso_app_iff_of_iso τ
      (asIso ((projectiveDerivedSectionAdjunction A).counit.app M))).1 hu
  · exact derivedUnit_isIso_of_projective P hP M hM

theorem moduleUnit_isIso_iff (P : Bimod B A) (Y : Derived A) :
    IsIso ((moduleTensorHomAdjunction P).unit.app Y) ↔
      IsIso ((derivedBimoduleAdjunction P).unit.app ((derivedEquivalence A).functor.obj Y)) := by
  let p := (derivedEquivalence A).toAdjunction.unit.app Y
  let u := (derivedEquivalence A).inverse.map
    ((derivedBimoduleAdjunction P).unit.app ((derivedEquivalence A).functor.obj Y))
  let v := (derivedBimoduleHom P ⋙ (derivedEquivalence A).inverse).map
    ((derivedEquivalence B).symm.toAdjunction.unit.app
      (((derivedEquivalence A).functor ⋙ derivedBimoduleTensor P).obj Y))
  constructor
  · intro h
    rw [MaoLuKoszulEvaluation.moduleTensorHomAdjunction, Adjunction.comp_unit_app, Adjunction.comp_unit_app] at h
    change IsIso ((p ≫ u) ≫ v) at h
    letI := h
    letI : IsIso (p ≫ u) := IsIso.of_isIso_comp_right (p ≫ u) v
    letI : IsIso u := IsIso.of_isIso_comp_left p u
    exact isIso_of_reflects_iso _ (derivedEquivalence A).inverse
  · intro h
    letI := h
    rw [MaoLuKoszulEvaluation.moduleTensorHomAdjunction, Adjunction.comp_unit_app, Adjunction.comp_unit_app]
    infer_instance

end

noncomputable section
variable {R : Type} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem strictUnit_quasiIso_of_compact_projective (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (MaoLuKoszulGenerators.rightActionUnit P))
    (M : LeftModule A) (hM : IsKProjective M)
    (hcompact : MaoLuCompact.IsCompact.{1,1,0} ((toDerived A).obj M)) :
    IsQuasiIso ((bimoduleTensorHomAdjunction P).unit.app M) := by
  have hder := (moduleUnit_isIso_iff P ((toDerived A).obj M)).1
    (moduleUnit_compact_isIso P hP hformality _ hcompact)
  have hmodel : IsIso ((derivedBimoduleAdjunction P).unit.app
      ((strictToHomotopyDerived A).obj M)) :=
    (NatTrans.isIso_app_iff_of_iso (derivedBimoduleAdjunction P).unit
      ((derivedEquivalenceFunctorFactors A).app M)).1 hder
  have hhomotopy := (derivedUnit_isIso_iff_of_projective P hP
    ((toModuleHomotopy A).obj M) ((isKProjective_iff M).1 hM)).1 hmodel
  have hstrict := (homotopyUnits_isIso_iff P ((toModuleHomotopy A).obj M)).2 hhomotopy
  exact (strictToHomotopyDerived_map_isIso_iff A _).1 hstrict

end
end MaoLuFullEvaluation
