import MaoLuFiniteHom.EquivalenceTransport
import MaoLuFiniteHom.ScalarTransport

namespace MaoLuFiniteHom
open CategoryTheory
noncomputable section
universe u v w z
variable {k : Type} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasShift C ℤ]
  {D : Type w} [Category.{z} D] [Preadditive D] [Linear k D] [HasShift D ℤ]

def shiftedHomEquivOfAdditiveEquivalence (F : C ≌ D)
    [F.functor.Additive] [F.functor.CommShift ℤ] (X Y : C) (n : ℤ) :
    (X ⟶ Y⟦n⟧) ≃ (F.functor.obj X ⟶ (F.functor.obj Y)⟦n⟧) :=
  (Equiv.ofBijective F.functor.map
    ⟨F.functor.map_injective, F.functor.map_surjective⟩).trans
      ((Iso.refl _).homCongr ((F.functor.commShiftIso n).app Y))

theorem finiteTotalHom_scalarChange_iff (F : C ≌ D)
    [F.functor.Additive] [F.functor.CommShift ℤ] (X Y : C)
    (hs : Function.Bijective (algebraMap k (End X)))
    (ht : Function.Bijective (algebraMap k (End (F.functor.obj X)))) :
    finiteTotalHom (k := k) X Y ↔ finiteTotalHom (k := k) (F.functor.obj X) (F.functor.obj Y) := by
  have hf (n : ℤ) : Module.Finite k (X ⟶ Y⟦n⟧) ↔
      Module.Finite k (F.functor.obj X ⟶ (F.functor.obj Y)⟦n⟧) :=
    (finiteHom_scalarChange_iff F X (Y⟦n⟧) hs ht).trans
      (Module.Finite.equiv_iff (Linear.homCongr k (Iso.refl _) ((F.functor.commShiftIso n).app Y)))
  let e := shiftedHomEquivOfAdditiveEquivalence F X Y
  constructor
  · intro h
    refine ⟨fun n => (hf n).1 (h.1 n), h.2.subset ?_⟩
    intro n hn hz
    exact hn ((equiv_subsingleton_iff (e n)).1 hz)
  · intro h
    refine ⟨fun n => (hf n).2 (h.1 n), h.2.subset ?_⟩
    intro n hn hz
    exact hn ((equiv_subsingleton_iff (e n)).2 hz)

end
end MaoLuFiniteHom
