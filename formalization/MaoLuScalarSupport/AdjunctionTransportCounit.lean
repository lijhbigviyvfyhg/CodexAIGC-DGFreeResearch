import Mathlib.CategoryTheory.Adjunction.Unique

universe u₁ u₂ v₁ v₂
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

theorem adjunctionOfNatIsoLeft_counit {F L : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) (e : F ≅ L) (Y : D) :
    (adj.ofNatIsoLeft e).counit.app Y = e.inv.app (G.obj Y) ≫ adj.counit.app Y := by
  have h := (adj.ofNatIsoLeft e).homEquiv_symm_apply (G.obj Y) Y (𝟙 (G.obj Y))
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [← h]
  dsimp only [Adjunction.ofNatIsoLeft]
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change e.inv.app (G.obj Y) ≫ (adj.homEquiv (G.obj Y) Y).symm (𝟙 _) = _
  rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]

end DGAlgebra
