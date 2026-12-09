import MaoLuFiniteCohomology.FiniteProperty
import MaoLuFiniteCohomology.BoundedModel

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits DGAlgebra HomologicalComplex
noncomputable section
variable {k : Type} [Field k] (A : DGAlgebra.Algebra k)

def strictShiftComponentIso (M : LeftModule A) (n q : ℤ) :
    ((shiftFunctor (LeftModule A) n).obj M).X.X q ≅ M.X.X (q + n) :=
  (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) q).mapIso
      (((forgetModule A).commShiftIso n).app M) ≪≫
    M.X.shiftFunctorObjXIso n q (q + n) (by omega)

def strictShiftCohomologyIso (M : LeftModule A) (n q : ℤ) :
    ((shiftFunctor (LeftModule A) n).obj M).X.homology q ≅ M.X.homology (q + n) :=
  (moduleCohomologyShiftIso A n q).app M

theorem strictProperty_shift_iff (P : ObjectProperty (Derived A))
    [P.IsClosedUnderIsomorphisms] [P.IsStableUnderShift ℤ] (M : LeftModule A) (n : ℤ) :
    P ((toDerived A).obj ((shiftFunctor (LeftModule A) n).obj M)) ↔ P ((toDerived A).obj M) :=
  (P.prop_iff_of_iso (((toDerived A).commShiftIso n).app M)).trans
    (P.prop_shift_iff_of_isStableUnderShift _ n)

theorem strict_cohomology_zero_iff (M : LeftModule A) (q : ℤ) :
    IsZero ((derivedCohomology A q).obj ((toDerived A).obj M)) ↔ IsZero (M.X.homology q) :=
  ((derivedCohomologyFactors A q).app M).isZero_iff

theorem finiteCohomology_strict_finite (M : LeftModule A)
    (hM : finiteCohomology A ((toDerived A).obj M)) (q : ℤ) :
    Module.Finite k (M.X.homology q) := by
  letI : Module.Finite k ((toDerived A ⋙ derivedCohomology A q).obj M) := hM.1 q
  exact Module.Finite.equiv ((derivedCohomologyFactors A q).app M).toLinearEquiv

theorem derived_isZero_of_strict_acyclic (M : LeftModule A)
    (hM : ∀ q : ℤ, IsZero (M.X.homology q)) : IsZero ((toDerived A).obj M) := by
  apply (derived_isZero_iff A _).2
  exact fun q => (strict_cohomology_zero_iff A M q).2 (hM q)

theorem component_zero_cohomology_zero (M : LeftModule A) (q : ℤ)
    (hq : IsZero (M.X.X q)) : IsZero (M.X.homology q) :=
  (exactAt_iff_isZero_homology M.X q).1 (ShortComplex.exact_of_isZero_X₂ (M.X.sc q) hq)

theorem quasiIso_homology_zero_iff {M N : LeftModule A} (f : M ⟶ N) (hf : IsQuasiIso f) (q : ℤ) :
    IsZero (M.X.homology q) ↔ IsZero (N.X.homology q) := by
  letI : QuasiIso f.hom := hf
  exact (asIso (homologyMap f.hom q)).isZero_iff

end
end MaoLuFiniteCohomology

