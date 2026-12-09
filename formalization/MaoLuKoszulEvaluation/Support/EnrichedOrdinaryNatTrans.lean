import MaoLuKoszulEvaluation.Support.EnrichedOrdinaryFunctor

universe u v u₁ u₂ v₁ v₂
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable (V : Type u) [Category.{v} V] [MonoidalCategory V]
  {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [EnrichedOrdinaryCategory V C] [EnrichedOrdinaryCategory V D]
  {F G : EnrichedFunctor V C D}

theorem enrichedNatTrans_whisker (α : EnrichedNatTrans F G) (X Y : C) :
    F.map X Y ≫ eHomWhiskerLeft V (F.obj X) ((eHomEquiv V).symm (α.app Y)) =
      G.map X Y ≫ eHomWhiskerRight V ((eHomEquiv V).symm (α.app X)) (G.obj Y) := by
  have h := EnrichedNatTrans.naturality α X Y
  rw [tensorHom_def, tensorHom_def'] at h
  simp only [eHomWhiskerLeft, eHomWhiskerRight, Equiv.apply_symm_apply]
  rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc]
  simpa only [Category.assoc] using h

def enrichedNatTransOfWhisker (app : ∀ X : C, F.obj X ⟶ G.obj X)
    (h : ∀ X Y : C,
      F.map X Y ≫ eHomWhiskerLeft V (F.obj X) (app Y) =
        G.map X Y ≫ eHomWhiskerRight V (app X) (G.obj Y)) : EnrichedNatTrans F G where
  app X := eHomEquiv V (app X)
  naturality X Y := by
    have hh := h X Y
    simp only [eHomWhiskerLeft, eHomWhiskerRight] at hh
    rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
      ← tensorHom_def_assoc, ← tensorHom_def'_assoc] at hh
    simp only [Center.tensorUnit_fst, Center.tensorUnit_snd_β, Iso.trans_hom, Iso.symm_hom,
      Category.assoc]
    apply (cancel_epi (λ_ (X ⟶[V] Y)).inv).1
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hh

theorem enrichedNatTransOfWhisker_app (app : ∀ X : C, F.obj X ⟶ G.obj X)
    (h : ∀ X Y : C,
      F.map X Y ≫ eHomWhiskerLeft V (F.obj X) (app Y) =
        G.map X Y ≫ eHomWhiskerRight V (app X) (G.obj Y)) (X : C) :
    (enrichedNatTransOfWhisker V app h).app X = eHomEquiv V (app X) := rfl

end DGAlgebra
