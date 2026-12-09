import MaoLuResidueOrbits

namespace MaoLuResidueParameters
open CategoryTheory MaoLuExt MaoLuExactModels
noncomputable section
universe u v w z
variable {R : Type} [CommRing R]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {D : Type w} [Category.{z} D] [Preadditive D] [Linear R D]

def functorEndAlgEquiv (F : C ⥤ D) [F.Additive] [F.Linear R] [F.Full] [F.Faithful]
    (X : C) : End X ≃ₐ[R] End (F.obj X) :=
  AlgEquiv.ofBijective (functorEndAlgHom F X) ⟨F.map_injective,F.map_surjective⟩

theorem functorEndAlgEquiv_apply (F : C ⥤ D) [F.Additive] [F.Linear R] [F.Full] [F.Faithful]
    (X : C) (a : End X) : functorEndAlgEquiv (R := R) F X a = F.map a := rfl

theorem conjugateEnd_iso_independent {X Y : C} (e f : X ≅ Y) (hY : CommutativeEnd Y) :
    conjugateEnd (R := R) e = conjugateEnd (R := R) f := by
  ext a
  change e.inv ≫ a ≫ e.hom = f.inv ≫ a ≫ f.hom
  have h := hY (e.inv ≫ f.hom) (f.inv ≫ a ≫ e.hom)
  simpa only [Category.assoc,Iso.hom_inv_id_assoc] using h

theorem commutativeEnd_map_fullFunctor (F : C ⥤ D) [F.Full]
    (X : C) (hX : CommutativeEnd X) : CommutativeEnd (F.obj X) := by
  intro f g
  obtain ⟨a,rfl⟩ := F.map_surjective f
  obtain ⟨b,rfl⟩ := F.map_surjective g
  rw [← F.map_comp,← F.map_comp,hX a b]

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Linear R]

def shiftedEndAlgAut (F : C ≌ C) [F.functor.Additive] [F.functor.Linear R]
    (X : C) (n : ℤ) (e : F.functor.obj X ≅ X⟦n⟧) : End X ≃ₐ[R] End X :=
  (functorEndAlgEquiv (R := R) F.functor X).trans
    ((conjugateEnd (R := R) e).trans (functorEndAlgEquiv (R := R) (shiftFunctor C n) X).symm)

theorem shiftedEndAlgAut_iso_independent (F : C ≌ C) [F.functor.Additive] [F.functor.Linear R]
    (X : C) (hX : CommutativeEnd X) (n : ℤ) (e f : F.functor.obj X ≅ X⟦n⟧) :
    shiftedEndAlgAut (R := R) F X n e = shiftedEndAlgAut (R := R) F X n f := by
  unfold shiftedEndAlgAut
  rw [conjugateEnd_iso_independent e f (commutativeEnd_map_fullFunctor (shiftFunctor C n) X hX)]

end
end MaoLuResidueParameters
