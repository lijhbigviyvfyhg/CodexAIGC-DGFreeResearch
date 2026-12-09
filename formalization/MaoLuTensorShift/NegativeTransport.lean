import MaoLuExactModels

namespace MaoLuTensorShift
open CategoryTheory MaoLuExactModels
noncomputable section
universe u v u' v'
variable {C : Type u} [Category.{v} C] [HasShift C ℤ]
  {D : Type u'} [Category.{v'} D] [HasShift D ℤ]

theorem noNegativeSelfHom_of_equivalence_shifted_images (E : C≌D) (X : C) (Y : D)
    (e : E.functor.obj X≅Y) (es : ∀ n : ℤ, E.functor.obj (X⟦n⟧)≅Y⟦n⟧)
    (h : NoNegativeSelfHom X) : NoNegativeSelfHom Y := by
  intro n hn
  refine ⟨fun f g => ?_⟩
  obtain ⟨a,ha⟩ := E.functor.map_surjective (e.hom≫f≫(es n).inv)
  obtain ⟨b,hb⟩ := E.functor.map_surjective (e.hom≫g≫(es n).inv)
  apply (cancel_epi e.hom).mp
  apply (cancel_mono (es n).inv).mp
  rw [Category.assoc,Category.assoc,←ha,←hb,(h n hn).elim a b]

end
end MaoLuTensorShift
