import DGAlgebra.ShortComplexCoproduct

universe u v w
open CategoryTheory Limits
noncomputable section
namespace DGAlgebra
variable {C : Type u} [Category.{v} C] [Abelian C] {S : Type w}
  [HasLimitsOfShape (Discrete S) C] [HasExactLimitsOfShape (Discrete S) C]

def discreteLimitπ (s : S) :
    (lim : (Discrete S ⥤ C) ⥤ C) ⟶ (evaluation (Discrete S) C).obj ⟨s⟩ where
  app F := limit.π F ⟨s⟩
  naturality _ _ φ := limMap_π φ ⟨s⟩

def shortComplexLimitModel (F : S → ShortComplex C) : ShortComplex C :=
  (shortComplexDiscreteDiagram F).map (lim : (Discrete S ⥤ C) ⥤ C)

def shortComplexLimitπ (F : S → ShortComplex C) (s : S) :
    shortComplexLimitModel F ⟶ F s :=
  (shortComplexDiscreteDiagram F).mapNatTrans (discreteLimitπ (C := C) s)

def shortComplexLimitFan (F : S → ShortComplex C) : Fan F :=
  Fan.mk (shortComplexLimitModel F) (shortComplexLimitπ F)

def shortComplexLimitModelIsLimit (F : S → ShortComplex C) :
    IsLimit (shortComplexLimitFan F) := by
  change IsLimit (ShortComplex.limitCone (Discrete.functor F))
  exact ShortComplex.isLimitLimitCone (Discrete.functor F)

def shortComplexProductHomologyIso (F : S → ShortComplex C) :
    (shortComplexLimitModel F).homology ≅ ∏ᶜ fun s => (F s).homology :=
  (shortComplexDiscreteDiagram F).mapHomologyIso (lim : (Discrete S ⥤ C) ⥤ C) ≪≫
    (lim : (Discrete S ⥤ C) ⥤ C).mapIso (shortComplexHomologyDiagramIso F)

theorem shortComplexLimitπ_homology_compare (F : S → ShortComplex C) (s : S) :
    (shortComplexProductHomologyIso F).hom ≫ Pi.π (fun s => (F s).homology) s =
      ShortComplex.homologyMap (shortComplexLimitπ F s) := by
  dsimp only [shortComplexProductHomologyIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc]
  change ((shortComplexDiscreteDiagram F).mapHomologyIso
      (lim : (Discrete S ⥤ C) ⥤ C)).hom ≫
    limMap (shortComplexHomologyDiagramIso F).hom ≫
      limit.π (Discrete.functor (fun s => (F s).homology)) ⟨s⟩ = _
  rw [limMap_π]
  dsimp only [shortComplexLimitπ]
  rw [ShortComplex.homologyMap_mapNatTrans]
  rfl

def shortComplexHomologyFanIsLimit (F : S → ShortComplex C) :
    IsLimit (Fan.mk (shortComplexLimitModel F).homology
      (fun s => ShortComplex.homologyMap (shortComplexLimitπ F s))) := by
  refine IsLimit.ofIsoLimit (productIsProduct (fun s => (F s).homology)) ?_
  refine Cones.ext (shortComplexProductHomologyIso F).symm ?_
  intro s
  apply (cancel_epi (shortComplexProductHomologyIso F).hom).1
  change (shortComplexProductHomologyIso F).hom ≫ Pi.π (fun s => (F s).homology) s.as =
    (shortComplexProductHomologyIso F).hom ≫
      (shortComplexProductHomologyIso F).inv ≫ ShortComplex.homologyMap (shortComplexLimitπ F s.as)
  rw [Iso.hom_inv_id_assoc, shortComplexLimitπ_homology_compare]

instance shortComplexHomology_preservesProduct (F : S → ShortComplex C) :
    PreservesLimit (Discrete.functor F) (ShortComplex.homologyFunctor C) :=
  preservesLimit_of_preserves_limit_cone (shortComplexLimitModelIsLimit F)
    ((isLimitMapConeFanMkEquiv (ShortComplex.homologyFunctor C) F
      (shortComplexLimitπ F)).symm (shortComplexHomologyFanIsLimit F))

instance shortComplexHomology_preservesProductsOfShape :
    PreservesLimitsOfShape (Discrete S) (ShortComplex.homologyFunctor C) :=
  preservesLimitsOfShape_of_discrete _

end DGAlgebra
