import MaoLuFiniteCohomology.ShortExactCells

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DGAlgebra
noncomputable section
variable {k : Type} [CommRing k] (A : DGAlgebra.Algebra k)

theorem strictShortExact_property_third (P : ObjectProperty (Derived A))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
    (S : ShortComplex (LeftModule A)) (hS : S.ShortExact)
    (h1 : P ((toDerived A).obj S.X₁)) (h2 : P ((toDerived A).obj S.X₂)) :
    P ((toDerived A).obj S.X₃) := by
  let E := (derivedEquivalence A).inverse
  let T := moduleShortExactTriangle S hS
  have hT := E.map_distinguished T (moduleShortExactTriangle_distinguished S hS)
  have hlast := P.ext_of_isTriangulatedClosed₃ (E.mapTriangle.obj T) hT
    (P.prop_of_iso (strictDerivedBackIso A S.X₁).symm h1)
    (P.prop_of_iso (strictDerivedBackIso A S.X₂).symm h2)
  exact P.prop_of_iso (strictDerivedBackIso A S.X₃) hlast

end
end MaoLuFiniteCohomology
