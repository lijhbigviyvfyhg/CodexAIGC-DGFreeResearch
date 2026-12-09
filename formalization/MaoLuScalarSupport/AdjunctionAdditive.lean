import MaoLuDGSupport.AdjunctionLinear
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

open CategoryTheory
namespace DGAlgebra
variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj in
theorem adjunction_left_additive [G.Additive] : F.Additive where
  map_add := by
    intro X Y f g
    apply (adj.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit]
    erw [G.map_add]
    rw [Preadditive.comp_add]
    erw [← adj.unit.naturality (f + g), ← adj.unit.naturality f, ← adj.unit.naturality g]
    change (f + g) ≫ adj.unit.app Y = f ≫ adj.unit.app Y + g ≫ adj.unit.app Y
    rw [Preadditive.add_comp]

include adj in
theorem adjunction_right_additive [F.Additive] : G.Additive where
  map_add := by
    intro X Y f g
    apply (adj.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit]
    erw [F.map_add]
    rw [Preadditive.add_comp]
    erw [adj.counit.naturality (f + g), adj.counit.naturality f, adj.counit.naturality g]
    change adj.counit.app X ≫ (f + g) = adj.counit.app X ≫ f + adj.counit.app X ≫ g
    rw [Preadditive.comp_add]

end DGAlgebra
