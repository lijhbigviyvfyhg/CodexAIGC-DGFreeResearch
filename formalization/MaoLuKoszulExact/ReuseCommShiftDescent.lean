import Mathlib.CategoryTheory.Shift.CommShift

/-! Shift comparison descends whenever restriction of functors is fully faithful. -/

open CategoryTheory CategoryTheory.Functor
noncomputable section
namespace MaoLuKoszulExact
variable {C D E : Type*} [Category C] [Category D] [Category E]
  (L : C ⥤ D) (F : C ⥤ E) (G : D ⥤ E) (e : L ⋙ G ≅ F)
  (A : Type*) [AddMonoid A] [HasShift C A] [HasShift D A] [HasShift E A]
  [L.CommShift A] [F.CommShift A]

def commShiftDescentPreIso (a : A) :
    L ⋙ (shiftFunctor D a ⋙ G) ≅ L ⋙ (G ⋙ shiftFunctor E a) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (L.commShiftIso a).symm G ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫ F.commShiftIso a ≪≫
        Functor.isoWhiskerRight e.symm _ ≪≫ Functor.associator _ _ _

theorem commShiftDescentPreIso_hom_app (a : A) (X : C) :
    (commShiftDescentPreIso L F G e A a).hom.app X =
      G.map ((L.commShiftIso a).inv.app X) ≫ e.hom.app (X⟦a⟧) ≫
        (F.commShiftIso a).hom.app X ≫ (shiftFunctor E a).map (e.inv.app X) := by
  simp [commShiftDescentPreIso]

variable [((Functor.whiskeringLeft C D E).obj L).Full]
  [((Functor.whiskeringLeft C D E).obj L).Faithful]

def commShiftDescentIso (a : A) : shiftFunctor D a ⋙ G ≅ G ⋙ shiftFunctor E a :=
  ((Functor.whiskeringLeft C D E).obj L).preimageIso (commShiftDescentPreIso L F G e A a)

@[reassoc]
theorem commShiftDescentIso_hom_app (a : A) (X : C) :
    (commShiftDescentIso L F G e A a).hom.app (L.obj X) =
      G.map ((L.commShiftIso a).inv.app X) ≫ e.hom.app (X⟦a⟧) ≫
        (F.commShiftIso a).hom.app X ≫ (shiftFunctor E a).map (e.inv.app X) := by
  have h := ((Functor.whiskeringLeft C D E).obj L).map_preimage
    (commShiftDescentPreIso L F G e A a).hom
  exact (NatTrans.congr_app h X).trans (commShiftDescentPreIso_hom_app L F G e A a X)

def commShiftDescent : G.CommShift A where
  iso := commShiftDescentIso L F G e A
  zero := by
    apply Iso.ext
    apply ((Functor.whiskeringLeft C D E).obj L).map_injective
    apply NatTrans.ext
    funext X
    change (commShiftDescentIso L F G e A 0).hom.app (L.obj X) =
      (Functor.CommShift.isoZero G A).hom.app (L.obj X)
    simp only [commShiftDescentIso_hom_app, Functor.comp_obj, Functor.commShiftIso_zero,
      Functor.CommShift.isoZero_inv_app, Functor.map_comp, Functor.CommShift.isoZero_hom_app,
      Category.assoc, ← NatTrans.naturality_assoc, ← NatTrans.naturality]
    dsimp
    simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
      Functor.id_obj, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]
  add a b := by
    apply Iso.ext
    apply ((Functor.whiskeringLeft C D E).obj L).map_injective
    apply NatTrans.ext
    funext X
    change (commShiftDescentIso L F G e A (a + b)).hom.app (L.obj X) =
      (Functor.CommShift.isoAdd (commShiftDescentIso L F G e A a)
        (commShiftDescentIso L F G e A b)).hom.app (L.obj X)
    simp only [commShiftDescentIso_hom_app, Functor.comp_obj, Functor.commShiftIso_add,
      Functor.CommShift.isoAdd_inv_app, Functor.map_comp, Functor.CommShift.isoAdd_hom_app,
      Category.assoc]
    congr 1
    rw [← cancel_epi (G.map ((shiftFunctor D b).map ((L.commShiftIso a).hom.app X))),
      ← G.map_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id,
      Functor.map_id, Category.id_comp]
    conv_lhs =>
      erw [← NatTrans.naturality_assoc]
      dsimp
      rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
        ← Functor.map_comp, Iso.inv_hom_id_app]
      dsimp
      rw [Functor.map_id, Category.comp_id, ← NatTrans.naturality]
      dsimp
    conv_rhs =>
      erw [← NatTrans.naturality_assoc]
      dsimp
      rw [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
      dsimp
      rw [Functor.map_id, Functor.map_id, Category.id_comp, commShiftDescentIso_hom_app,
        Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
        Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]

theorem commShiftDescent_compatibility :
    letI := commShiftDescent L F G e A
    NatTrans.CommShift e.hom A := by
  letI := commShiftDescent L F G e A
  constructor
  intro a
  ext X
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.commShiftIso_comp_hom_app]
  change (G.map ((L.commShiftIso a).hom.app X) ≫
    (commShiftDescentIso L F G e A a).hom.app (L.obj X)) ≫
      (shiftFunctor E a).map (e.hom.app X) = e.hom.app (X⟦a⟧) ≫ (F.commShiftIso a).hom.app X
  rw [commShiftDescentIso_hom_app]
  simp only [Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, Functor.map_id, Iso.inv_hom_id_app, Category.id_comp]
  exact congrArg (fun f => e.hom.app (X⟦a⟧) ≫ f)
    (Category.comp_id ((F.commShiftIso a).hom.app X))

end MaoLuKoszulExact
