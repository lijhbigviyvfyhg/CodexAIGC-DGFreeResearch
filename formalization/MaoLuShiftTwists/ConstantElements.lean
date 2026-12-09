import MaoLuShiftTwists.ElementRestriction

namespace MaoLuShiftTwists
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuTwistFaithful
noncomputable section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

theorem constantElement_map (f : S →ₐ[R] T) (s : S) :
    constantElement (R := R) s ≫ (constantAlgebraMap f).hom = constantElement (R := R) (f s) := by
  apply from_single_hom_ext
  apply (cancel_epi (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv).1
  rw [HomologicalComplex.comp_f,←Category.assoc,constantElement_component,constantElement_component]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  exact Subtype.ext (map_smul f r s)

end
end MaoLuShiftTwists
