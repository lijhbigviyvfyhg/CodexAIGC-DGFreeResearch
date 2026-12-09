import DGAlgebra.Complexes
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.Algebra.Homology.ShortComplex.Limits
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-! Homology of short complexes commutes with exact coproducts. -/

universe u v w
open CategoryTheory Limits
noncomputable section
namespace DGAlgebra
variable {C : Type u} [Category.{v} C] [Abelian C] {S : Type w}

instance discreteEvaluation_preservesFiniteLimits (s : Discrete S) :
    PreservesFiniteLimits ((evaluation (Discrete S) C).obj s) where
  preservesFiniteLimits _ := inferInstance

instance discreteEvaluation_preservesFiniteColimits (s : Discrete S) :
    PreservesFiniteColimits ((evaluation (Discrete S) C).obj s) where
  preservesFiniteColimits _ := inferInstance

variable [HasColimitsOfShape (Discrete S) C] [HasExactColimitsOfShape (Discrete S) C]

def discreteColimitι (s : S) :
    (evaluation (Discrete S) C).obj ⟨s⟩ ⟶
      (colim : (Discrete S ⥤ C) ⥤ C) where
  app F := colimit.ι F ⟨s⟩
  naturality _ _ φ := (ι_colimMap φ ⟨s⟩).symm

def shortComplexDiscreteDiagram (F : S → ShortComplex C) :
    ShortComplex (Discrete S ⥤ C) :=
  (ShortComplex.functorEquivalence (Discrete S) C).inverse.obj (Discrete.functor F)

def shortComplexColimitModel (F : S → ShortComplex C) : ShortComplex C :=
  (shortComplexDiscreteDiagram F).map (colim : (Discrete S ⥤ C) ⥤ C)

def shortComplexColimitι (F : S → ShortComplex C) (s : S) :
    F s ⟶ shortComplexColimitModel F :=
  (shortComplexDiscreteDiagram F).mapNatTrans (discreteColimitι (C := C) s)

def shortComplexColimitCofan (F : S → ShortComplex C) : Cofan F :=
  Cofan.mk (shortComplexColimitModel F) (shortComplexColimitι F)

def shortComplexColimitModelIsColimit (F : S → ShortComplex C) :
    IsColimit (shortComplexColimitCofan F) := by
  change IsColimit (ShortComplex.colimitCocone (Discrete.functor F))
  exact ShortComplex.isColimitColimitCocone (Discrete.functor F)

def shortComplexHomologyDiagramIso (F : S → ShortComplex C) :
    (shortComplexDiscreteDiagram F).homology ≅ Discrete.functor (fun s => (F s).homology) :=
  Discrete.natIso (fun s =>
    ((shortComplexDiscreteDiagram F).mapHomologyIso ((evaluation (Discrete S) C).obj s)).symm)

def shortComplexCoproductHomologyIso (F : S → ShortComplex C) :
    (shortComplexColimitModel F).homology ≅ ∐ fun s => (F s).homology :=
  (shortComplexDiscreteDiagram F).mapHomologyIso
      (colim : (Discrete S ⥤ C) ⥤ C) ≪≫
    (colim : (Discrete S ⥤ C) ⥤ C).mapIso (shortComplexHomologyDiagramIso F)

theorem shortComplexColimitι_homology_compare (F : S → ShortComplex C) (s : S) :
    ShortComplex.homologyMap (shortComplexColimitι F s) ≫ (shortComplexCoproductHomologyIso F).hom =
      Sigma.ι (fun s => (F s).homology) s := by
  change ShortComplex.homologyMap ((shortComplexDiscreteDiagram F).mapNatTrans (discreteColimitι (C := C) s)) ≫
    ((shortComplexDiscreteDiagram F).mapHomologyIso
        (colim : (Discrete S ⥤ C) ⥤ C)).hom ≫
      (colim : (Discrete S ⥤ C) ⥤ C).map
        (shortComplexHomologyDiagramIso F).hom = _
  rw [ShortComplex.homologyMap_mapNatTrans]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change ((shortComplexDiscreteDiagram F).mapHomologyIso
      ((evaluation (Discrete S) C).obj ⟨s⟩)).hom ≫
      colimit.ι (shortComplexDiscreteDiagram F).homology ⟨s⟩ ≫
        colimMap (shortComplexHomologyDiagramIso F).hom = _
  rw [ι_colimMap]
  change ((shortComplexDiscreteDiagram F).mapHomologyIso
      ((evaluation (Discrete S) C).obj ⟨s⟩)).hom ≫
      ((shortComplexDiscreteDiagram F).mapHomologyIso
        ((evaluation (Discrete S) C).obj ⟨s⟩)).inv ≫ _ = _
  exact Iso.hom_inv_id_assoc _ _

def shortComplexHomologyCofanIsColimit (F : S → ShortComplex C) :
    IsColimit (Cofan.mk (shortComplexColimitModel F).homology
      (fun s => ShortComplex.homologyMap (shortComplexColimitι F s))) := by
  refine IsColimit.ofIsoColimit (coproductIsCoproduct (fun s => (F s).homology)) ?_
  refine Cocones.ext (shortComplexCoproductHomologyIso F).symm ?_
  intro s
  apply (cancel_mono (shortComplexCoproductHomologyIso F).hom).1
  change (Sigma.ι (fun s => (F s).homology) s.as ≫ (shortComplexCoproductHomologyIso F).inv) ≫
      (shortComplexCoproductHomologyIso F).hom =
    ShortComplex.homologyMap (shortComplexColimitι F s.as) ≫ (shortComplexCoproductHomologyIso F).hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, shortComplexColimitι_homology_compare]

instance shortComplexHomology_preservesCoproduct (F : S → ShortComplex C) :
    PreservesColimit (Discrete.functor F) (ShortComplex.homologyFunctor C) :=
  preservesColimit_of_preserves_colimit_cocone (shortComplexColimitModelIsColimit F)
    ((isColimitMapCoconeCofanMkEquiv (ShortComplex.homologyFunctor C) F
      (shortComplexColimitι F)).symm (shortComplexHomologyCofanIsColimit F))

instance shortComplexHomology_preservesCoproductsOfShape :
    PreservesColimitsOfShape (Discrete S) (ShortComplex.homologyFunctor C) :=
  preservesColimitsOfShape_of_discrete _

end DGAlgebra
