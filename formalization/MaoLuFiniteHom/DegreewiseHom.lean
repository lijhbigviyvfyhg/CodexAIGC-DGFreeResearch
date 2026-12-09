import MaoLuFiniteHom.TotalHom

namespace MaoLuFiniteHom
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
noncomputable section
universe u v
variable {k : Type} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear k]

def degreewiseFiniteHom (X Y : C) : Prop := ∀ n : ℤ, Module.Finite k (X ⟶ Y⟦n⟧)

def degreewiseHomSource (Y : C) : ObjectProperty C := fun X => degreewiseFiniteHom (k := k) X Y

instance degreewiseHomSource_isoClosed (Y : C) :
    (degreewiseHomSource (k := k) Y).IsClosedUnderIsomorphisms where
  of_iso e hX n := by
    letI := hX n
    exact Module.Finite.equiv (Linear.homCongr k e (Iso.refl _))

instance degreewiseHomSource_zero (Y : C) : (degreewiseHomSource (k := k) Y).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, fun n => by
    letI : Subsingleton ((0 : C) ⟶ Y⟦n⟧) := ⟨fun f g => (isZero_zero C).eq_of_src f g⟩
    infer_instance⟩

instance degreewiseHomSource_shift (Y : C) :
    (degreewiseHomSource (k := k) Y).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨by
    intro X hX n
    letI := hX (n - a)
    exact Module.Finite.equiv (shiftedSourceHomEquiv (k := k) X Y a n).symm⟩

instance degreewiseHomSource_triangulated (Y : C) :
    (degreewiseHomSource (k := k) Y).IsTriangulated where
  ext₂' T hT h1 h3 := by
    apply (degreewiseHomSource (k := k) Y).le_isoClosure
    intro n
    exact finite_middle_exact _ (triangleHomSequence_exact T hT (Y⟦n⟧)) (h3 n) (h1 n)

theorem degreewiseFiniteHom_retract {X W : C} (Y : C) (j : X ⟶ W) (r : W ⟶ X)
    (hr : j ≫ r = 𝟙 X) (hW : degreewiseFiniteHom (k := k) W Y) :
    degreewiseFiniteHom (k := k) X Y := by
  intro n
  letI := hW n
  apply Module.Finite.of_injective (Linear.leftComp k (Y⟦n⟧) r)
  intro f g hfg
  have h := congrArg (fun z : W ⟶ Y⟦n⟧ => j ≫ z) hfg
  change j ≫ (r ≫ f) = j ≫ (r ≫ g) at h
  simpa only [← Category.assoc, hr, Category.id_comp] using h

end
end MaoLuFiniteHom
