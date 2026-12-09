import MaoLuKoszulEvaluation.DerivedRegularUnit

set_option maxHeartbeats 1000000

namespace MaoLuKoszulEvaluation
open CategoryTheory DGAlgebra MaoLuTensorAction MaoLuKoszulPerfect MaoLuKoszulRestricted
open MaoLuDual MaoLuKoszulGenerators
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def moduleTensorPreIso (P : Bimod B A) :
    toDerived A ⋙ moduleTensorFunctor P ≅
      strictToHomotopyDerived A ⋙ (derivedBimoduleTensor P ⋙ (derivedEquivalence B).inverse) :=
  (Functor.associator (toDerived A)
    ((derivedEquivalence A).functor ⋙ derivedBimoduleTensor P) (derivedEquivalence B).inverse).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator (toDerived A)
      (derivedEquivalence A).functor (derivedBimoduleTensor P)).symm (derivedEquivalence B).inverse ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (derivedEquivalenceFunctorFactors A) (derivedBimoduleTensor P))
      (derivedEquivalence B).inverse ≪≫
    Functor.associator _ _ _

def moduleTensorProjectiveIso (P : Bimod B A) (M : LeftModule A) (hM : IsKProjective M) :
    (moduleTensorFunctor P).obj ((toDerived A).obj M) ≅
      (toDerived B).obj ((bimoduleTensorModuleFunctor P).obj M) :=
  (moduleTensorPreIso P).app M ≪≫
    (derivedEquivalence B).inverse.mapIso (derivedBimoduleTensorProjectiveIso P M hM) ≪≫
    (derivedEquivalenceInverseFactors B).app ((bimoduleTensorModuleFunctor P).obj M)

def moduleTensorRegularImage (P : Bimod B A) :
    (moduleTensorFunctor P).obj ((toDerived A).obj (regularModule A)) ≅
      (toDerived B).obj (InternalBimodule.toLeftModule P) :=
  moduleTensorProjectiveIso P (regularModule A) (isKProjective_regularModule A) ≪≫
    (toDerived B).mapIso (moduleRegularTensorIso P)

theorem moduleCounit_at_source_isIso (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (rightActionUnit P)) :
    IsIso ((moduleTensorHomAdjunction P).counit.app
      ((toDerived B).obj (InternalBimodule.toLeftModule P))) := by
  let X := (toDerived A).obj (regularModule A)
  letI := moduleRegularUnit_isIso P hP hformality
  letI : IsIso (𝟙 ((moduleTensorFunctor P).obj X)) := by infer_instance
  have h : IsIso ((moduleTensorHomAdjunction P).counit.app ((moduleTensorFunctor P).obj X)) :=
    IsIso.of_isIso_fac_left ((moduleTensorHomAdjunction P).left_triangle_components X)
  exact (NatTrans.isIso_app_iff_of_iso (moduleTensorHomAdjunction P).counit
    (moduleTensorRegularImage P)).1 h

end

noncomputable section
variable {R : Type} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem moduleUnit_compact_isIso (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (rightActionUnit P)) (X : Derived A)
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    IsIso ((moduleTensorHomAdjunction P).unit.app X) := by
  obtain ⟨Y,hY,j,r,hjr⟩ := MaoLuFiniteCells.every_compact_DG_finiteCell_retract A X hX
  have h : IsIso ((moduleTensorHomAdjunction P).unit.app Y) :=
    hY (componentIsoProperty (moduleTensorHomAdjunction P).unit) inferInstance inferInstance
      (moduleRegularUnit_isIso P hP hformality)
  exact componentIso_of_retract (moduleTensorHomAdjunction P).unit j r hjr h

theorem moduleCounit_retractCells_isIso (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (rightActionUnit P)) (X : Derived B)
    (hX : retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P)) X) :
    IsIso ((moduleTensorHomAdjunction P).counit.app X) :=
  componentIso_retractCells (moduleTensorHomAdjunction P).counit
    (moduleCounit_at_source_isIso P hP hformality) inferInstance hX

theorem moduleFunctor_retractCells (F : Derived A ⥤ Derived B)
    [F.Additive] [F.CommShift ℤ] [F.IsTriangulated] {G X : Derived A}
    (hX : retractCells G X) : retractCells (F.obj G) (F.obj X) := by
  obtain ⟨Y,hY,j,r,hjr⟩ := hX
  exact ⟨F.obj Y, MaoLuFiniteCells.finiteCell_map F hY,
    F.map j, F.map r, by rw [← F.map_comp, hjr, F.map_id]⟩

theorem moduleTensor_compact_image (P : Bimod B A) (X : Derived A)
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P))
      ((moduleTensorFunctor P).obj X) :=
  retractCells_change_generator (moduleTensorRegularImage P)
    (moduleFunctor_retractCells (moduleTensorFunctor P)
      (MaoLuFiniteCells.every_compact_DG_finiteCell_retract A X hX))

def moduleHomSourceImageIso (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (rightActionUnit P)) :
    (moduleHomFunctor P).obj ((toDerived B).obj (InternalBimodule.toLeftModule P)) ≅
      (toDerived A).obj (regularModule A) := by
  letI := moduleRegularUnit_isIso P hP hformality
  exact ((asIso ((moduleTensorHomAdjunction P).unit.app ((toDerived A).obj (regularModule A)))) ≪≫
    (moduleHomFunctor P).mapIso (moduleTensorRegularImage P)).symm

theorem moduleHom_cells_image_compact (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (rightActionUnit P)) (X : Derived B)
    (hX : retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P)) X) :
    MaoLuCompact.IsCompact.{1,1,0} ((moduleHomFunctor P).obj X) :=
  retractCells_compact (MaoLuTiltingAction.regularDerived_compact A)
    (retractCells_change_generator (moduleHomSourceImageIso P hP hformality)
      (moduleFunctor_retractCells (moduleHomFunctor P) hX))

/-- This equivalence uses the actual tensor and Hom adjunction and its own
canonical unit and counit, restricted to the proved generated subcategories. -/
def compactMoritaEquivalence (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (rightActionUnit P)) :
    (perfectObjects A).FullSubcategory ≌
      (retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P))).FullSubcategory :=
  restrictedAdjunctionEquivalence (moduleTensorHomAdjunction P)
    (perfectObjects A) (retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P)))
    (moduleTensor_compact_image P) (moduleHom_cells_image_compact P hP hformality)
    (moduleUnit_compact_isIso P hP hformality) (moduleCounit_retractCells_isIso P hP hformality)

end
end MaoLuKoszulEvaluation
