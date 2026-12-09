import MaoLuFiniteHom.CompactCriterion

namespace MaoLuFiniteHom
open CategoryTheory DGAlgebra MaoLuFiniteCohomology
noncomputable section
universe u v w z
variable {k : Type} [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasShift C ℤ]
  {D : Type w} [Category.{z} D] [Preadditive D] [Linear k D] [HasShift D ℤ]

def shiftedHomEquivOfLinearEquivalence (F : C ≌ D)
    [F.functor.Additive] [F.functor.Linear k] [F.functor.CommShift ℤ]
    (X Y : C) (n : ℤ) : (X ⟶ Y⟦n⟧) ≃ₗ[k] (F.functor.obj X ⟶ (F.functor.obj Y)⟦n⟧) :=
  (fullyFaithfulLinearHomEquiv F.functor X (Y⟦n⟧)).trans
    (Linear.homCongr k (Iso.refl _) ((F.functor.commShiftIso n).app Y))

theorem finiteTotalHom_equivalence_iff (F : C ≌ D)
    [F.functor.Additive] [F.functor.Linear k] [F.functor.CommShift ℤ] (X Y : C) :
    finiteTotalHom (k := k) X Y ↔ finiteTotalHom (k := k) (F.functor.obj X) (F.functor.obj Y) := by
  let e := shiftedHomEquivOfLinearEquivalence (k := k) F X Y
  constructor
  · intro h
    refine ⟨fun n => ?_, h.2.subset ?_⟩
    · letI := h.1 n
      exact Module.Finite.equiv (e n)
    · intro n hn hz
      exact hn ((equiv_subsingleton_iff (e n).toEquiv).1 hz)
  · intro h
    refine ⟨fun n => ?_, h.2.subset ?_⟩
    · letI := h.1 n
      exact Module.Finite.equiv (e n).symm
    · intro n hn hz
      exact hn ((equiv_subsingleton_iff (e n).toEquiv).2 hz)

variable (A B : DGAlgebra.Algebra k)

/-- No image of the residue module is postulated: the compact-probe criterion
forces preservation of actual finite total cohomology. -/
theorem finiteCohomology_linearEquivalence_iff (F : Derived A ≌ Derived B)
    [F.functor.Additive] [F.functor.Linear k] [F.functor.CommShift ℤ] (Y : Derived A) :
    finiteCohomology A Y ↔ finiteCohomology B (F.functor.obj Y) := by
  letI : F.inverse.Additive := F.inverse_additive
  letI : F.symm.functor.Additive := inferInstanceAs (F.inverse.Additive)
  constructor
  · intro hY
    apply (finiteCohomology_iff_compactTotalHom B _).2
    intro X hX
    have h := finiteCohomology_compactTotalHom A Y hY (F.inverse.obj X)
      (MaoLuTiltingAction.compact_map_equivalence F.symm hX)
    have hm := (finiteTotalHom_equivalence_iff (k := k) F _ Y).1 h
    exact (finiteHomSource (k := k) (F.functor.obj Y)).prop_of_iso (F.counitIso.app X) hm
  · intro hY
    apply (finiteCohomology_iff_compactTotalHom A Y).2
    intro X hX
    apply (finiteTotalHom_equivalence_iff (k := k) F X Y).2
    exact finiteCohomology_compactTotalHom B _ hY _
      (MaoLuTiltingAction.compact_map_equivalence F hX)

end
end MaoLuFiniteHom
