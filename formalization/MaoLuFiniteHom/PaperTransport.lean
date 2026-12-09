import MaoLuFiniteHom.OriginalRestriction

namespace MaoLuFiniteHom
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuKoszulRestricted
open MaoLuFiniteCohomology MaoLuKoszulPerfect
noncomputable section
variable (k : Type) [Field k] [IsAlgClosed k]

/-- An arbitrary additive shift-compatible equivalence restricts to the actual
finite-cohomology categories; the given functor is retained. -/
def paperFiniteCohomologyRestriction
    (F : Derived (dgAlgebra (data1 k)) ≌ Derived (dgAlgebra (data2 k)))
    [F.functor.Additive] [F.functor.CommShift ℤ] :
    (finiteCohomology (dgAlgebra (data1 k))).FullSubcategory ≌
      (finiteCohomology (dgAlgebra (data2 k))).FullSubcategory :=
  originalFiniteCohomologyRestriction (data1 k) (data2 k) F

/-- This is induced by an equivalence of the original DG derived categories,
using the two previously proved actual Koszul dualities. -/
def paperPerfectEquivalenceFromDerivedEquivalence
    (F : Derived (dgAlgebra (data1 k)) ≌ Derived (dgAlgebra (data2 k)))
    [F.functor.Additive] [F.functor.CommShift ℤ] :
    (perfectObjects (constantAlgebra (R := k) (Truncated k 3))).FullSubcategory ≌
      (perfectObjects (constantAlgebra (R := k) (Truncated k 4))).FullSubcategory :=
  (koszulFiniteCohomologyPerfectEquivalence1 k).symm.trans
    ((paperFiniteCohomologyRestriction k F).op.trans
      (koszulFiniteCohomologyPerfectEquivalence2 k))

theorem paper_residue_image_has_finiteCohomology
    (F : Derived (dgAlgebra (data1 k)) ≌ Derived (dgAlgebra (data2 k)))
    [F.functor.Additive] [F.functor.CommShift ℤ] :
    finiteCohomology (dgAlgebra (data2 k))
      (F.functor.obj ((toDerived (dgAlgebra (data1 k))).obj (MaoLuExt.trivialModule (data1 k)))) :=
  original_finiteCohomology_equivalence (data1 k) (data2 k) F _
    (originalResidue_finiteCohomology (data1 k))

end
end MaoLuFiniteHom
