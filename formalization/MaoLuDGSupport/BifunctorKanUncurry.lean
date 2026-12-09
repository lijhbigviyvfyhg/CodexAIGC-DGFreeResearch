import MaoLuDGSupport.BifunctorKanExtension

/-! The simultaneous, uncurried Kan extension of a universal bifunctor. -/

universe u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ v₅
open CategoryTheory CategoryTheory.Functor
noncomputable section
namespace DGAlgebra
variable {C₁ : Type u₁} {C₂ : Type u₂} {D₁ : Type u₃} {D₂ : Type u₄} {E : Type u₅}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} D₁]
  [Category.{v₄} D₂] [Category.{v₅} E]
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂)
  (F : C₁ ⥤ C₂ ⥤ E) (G : D₁ ⥤ D₂ ⥤ E)
  (η : F ⟶ bifunctorRestriction L₁ L₂ G)

def bifunctorUncurryUnit :
    Functor.uncurry.obj F ⟶ L₁.prod L₂ ⋙ Functor.uncurry.obj G :=
  Functor.uncurry.map η ≫ (uncurryBifunctorRestrictionIso L₁ L₂ G).hom

variable [((Functor.whiskeringLeft C₂ D₂ E).obj L₂).Full]
  [((Functor.whiskeringLeft C₂ D₂ E).obj L₂).Faithful]
  [(G ⋙ (Functor.whiskeringLeft C₂ D₂ E).obj L₂).IsLeftKanExtension η]

def bifunctorUncurryHomEquiv (H : D₁ × D₂ ⥤ E) :
    (Functor.uncurry.obj G ⟶ H) ≃ (Functor.uncurry.obj F ⟶ L₁.prod L₂ ⋙ H) :=
  (Functor.currying.toAdjunction.homEquiv G H).trans
    ((bifunctorKanHomEquiv L₁ L₂ F G η (Functor.curry.obj H)).trans
      (Functor.fullyFaithfulUncurry.homEquiv.trans
        (((uncurryBifunctorRestrictionIso L₁ L₂
          (Functor.curry.obj H)) ≪≫
            Functor.isoWhiskerLeft (L₁.prod L₂) (Functor.currying.counitIso.app H)).homToEquiv)))

theorem bifunctorUncurryHomEquiv_apply (H : D₁ × D₂ ⥤ E)
    (γ : Functor.uncurry.obj G ⟶ H) :
    bifunctorUncurryHomEquiv L₁ L₂ F G η H γ =
      bifunctorUncurryUnit L₁ L₂ F G η ≫ whiskerLeft (L₁.prod L₂) γ := by
  ext ⟨X₁, X₂⟩
  simp only [bifunctorUncurryHomEquiv, Equiv.trans_apply]
  simp [bifunctorUncurryUnit, uncurryBifunctorRestrictionIso,
    Functor.FullyFaithful.homEquiv, Adjunction.homEquiv_unit, Functor.currying]
  rw [bifunctorKanHomEquiv_apply]
  change (η.app X₁).app X₂ ≫ (𝟙 _ ≫ γ.app (L₁.obj X₁, L₂.obj X₂)) = _
  rw [Category.id_comp]

instance bifunctorUncurry_isLeftKanExtension :
    (Functor.uncurry.obj G).IsLeftKanExtension (bifunctorUncurryUnit L₁ L₂ F G η) where
  nonempty_isUniversal := by
    refine ⟨Limits.IsInitial.ofUniqueHom (fun ex => ?_) (fun ex m => ?_)⟩
    · refine StructuredArrow.homMk
        ((bifunctorUncurryHomEquiv L₁ L₂ F G η ex.right).symm ex.hom) ?_
      change bifunctorUncurryUnit L₁ L₂ F G η ≫ whiskerLeft (L₁.prod L₂)
        ((bifunctorUncurryHomEquiv L₁ L₂ F G η ex.right).symm ex.hom) = ex.hom
      rw [← bifunctorUncurryHomEquiv_apply]
      exact (bifunctorUncurryHomEquiv L₁ L₂ F G η ex.right).apply_symm_apply ex.hom
    · apply StructuredArrow.ext
      apply (bifunctorUncurryHomEquiv L₁ L₂ F G η ex.right).injective
      rw [bifunctorUncurryHomEquiv_apply]
      exact (StructuredArrow.w m).trans
        ((bifunctorUncurryHomEquiv L₁ L₂ F G η ex.right).apply_symm_apply ex.hom).symm

end DGAlgebra
