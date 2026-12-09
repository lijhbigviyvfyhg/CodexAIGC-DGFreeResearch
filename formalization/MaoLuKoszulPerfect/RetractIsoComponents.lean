import Mathlib.CategoryTheory.Functor.FullyFaithful

namespace MaoLuKoszulPerfect
open CategoryTheory
noncomputable section

theorem componentIso_of_retract {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (τ : F ⟶ G) {X Y : C} (j : X ⟶ Y) (r : Y ⟶ X)
    (hjr : j ≫ r = 𝟙 X) (hY : IsIso (τ.app Y)) : IsIso (τ.app X) := by
  letI := hY
  refine ⟨⟨G.map j ≫ inv (τ.app Y) ≫ F.map r,?_,?_⟩⟩
  · calc
      τ.app X ≫ (G.map j ≫ inv (τ.app Y) ≫ F.map r) =
          F.map j ≫ τ.app Y ≫ inv (τ.app Y) ≫ F.map r := by rw [← τ.naturality_assoc]
      _ = F.map j ≫ F.map r := by rw [IsIso.hom_inv_id_assoc]
      _ = F.map (j ≫ r) := (F.map_comp j r).symm
      _ = 𝟙 _ := by rw [hjr,F.map_id]
  · calc
      (G.map j ≫ inv (τ.app Y) ≫ F.map r) ≫ τ.app X =
          G.map j ≫ inv (τ.app Y) ≫ τ.app Y ≫ G.map r := by
            simp only [Category.assoc,τ.naturality]
      _ = G.map j ≫ G.map r := by rw [IsIso.inv_hom_id_assoc]
      _ = G.map (j ≫ r) := (G.map_comp j r).symm
      _ = 𝟙 _ := by rw [hjr,G.map_id]

end
end MaoLuKoszulPerfect
