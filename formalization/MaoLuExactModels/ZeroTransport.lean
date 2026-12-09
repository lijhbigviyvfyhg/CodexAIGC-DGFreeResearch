import MaoLuExactModels.SelfHomTransport

namespace MaoLuExactModels
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v u' v'
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]

theorem reflectsIsZero_of_faithful (F : C⥤D) [F.Faithful] [F.PreservesZeroMorphisms]
    (X : C) (h : IsZero (F.obj X)) : IsZero X := by
  apply (IsZero.iff_id_eq_zero X).mpr
  apply F.map_injective
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero]
  exact h.eq_of_src _ _

theorem nonzero_map_equivalence (E : C≌D) [E.functor.PreservesZeroMorphisms]
    (X : C) (h : ¬IsZero X) : ¬IsZero (E.functor.obj X) :=
  fun hz => h (reflectsIsZero_of_faithful E.functor X hz)

end
end MaoLuExactModels
