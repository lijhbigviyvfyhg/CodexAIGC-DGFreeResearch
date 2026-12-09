import MaoLuFiniteHom.TotalHom

namespace MaoLuFiniteHom
open CategoryTheory CategoryTheory.Linear
noncomputable section
universe u v w z
variable {k : Type} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type w} [Category.{z} D] [Preadditive D] [Linear k D]

def endomorphismRingEquiv (F : C ≌ D) [F.functor.Additive] (X : C) :
    End X ≃+* End (F.functor.obj X) :=
  RingEquiv.ofBijective ({
    toFun := F.functor.map
    map_zero' := F.functor.map_zero X X
    map_one' := F.functor.map_id X
    map_add' := fun _ _ => F.functor.map_add
    map_mul' := fun f g => F.functor.map_comp g f } : End X →+* End (F.functor.obj X))
    ⟨F.functor.map_injective, F.functor.map_surjective⟩

/-- The scalar change is deduced from the two endomorphism rings. -/
def scalarChange (F : C ≌ D) [F.functor.Additive] (X : C)
    (hs : Function.Bijective (algebraMap k (End X)))
    (ht : Function.Bijective (algebraMap k (End (F.functor.obj X)))) : k ≃+* k :=
  (RingEquiv.ofBijective (algebraMap k (End X)) hs).trans
    ((endomorphismRingEquiv F X).trans
      (RingEquiv.ofBijective (algebraMap k (End (F.functor.obj X))) ht).symm)

theorem map_scalar_identity (F : C ≌ D) [F.functor.Additive] (X : C)
    (hs : Function.Bijective (algebraMap k (End X)))
    (ht : Function.Bijective (algebraMap k (End (F.functor.obj X)))) (r : k) :
    F.functor.map (r • 𝟙 X) = scalarChange F X hs ht r • 𝟙 (F.functor.obj X) := by
  have h := (RingEquiv.ofBijective (algebraMap k (End (F.functor.obj X))) ht).apply_symm_apply
    ((endomorphismRingEquiv F X) ((RingEquiv.ofBijective (algebraMap k (End X)) hs) r))
  change algebraMap k (End (F.functor.obj X)) (scalarChange F X hs ht r) =
    F.functor.map (algebraMap k (End X) r) at h
  simpa only [Algebra.algebraMap_eq_smul_one, End.one_def] using h.symm

def scalarSemilinearHom (F : C ≌ D) [F.functor.Additive] (X Y : C)
    (hs : Function.Bijective (algebraMap k (End X)))
    (ht : Function.Bijective (algebraMap k (End (F.functor.obj X)))) :
    (X ⟶ Y) →ₛₗ[(scalarChange F X hs ht).toRingHom] (F.functor.obj X ⟶ F.functor.obj Y) where
  toFun := F.functor.map
  map_add' := fun _ _ => F.functor.map_add
  map_smul' r f := by
    calc
      F.functor.map (r • f) = F.functor.map ((r • 𝟙 X) ≫ f) := by
        rw [smul_comp, Category.id_comp]
      _ = F.functor.map (r • 𝟙 X) ≫ F.functor.map f := F.functor.map_comp _ _
      _ = scalarChange F X hs ht r • F.functor.map f := by
        rw [map_scalar_identity F X hs ht, smul_comp, Category.id_comp]

/-- Additivity suffices once scalar endomorphisms are proved exhaustive. -/
theorem finiteHom_scalarChange_iff (F : C ≌ D) [F.functor.Additive] (X Y : C)
    (hs : Function.Bijective (algebraMap k (End X)))
    (ht : Function.Bijective (algebraMap k (End (F.functor.obj X)))) :
    Module.Finite k (X ⟶ Y) ↔ Module.Finite k (F.functor.obj X ⟶ F.functor.obj Y) := by
  letI : RingHomSurjective (scalarChange F X hs ht).toRingHom :=
    ⟨(scalarChange F X hs ht).surjective⟩
  exact (scalarSemilinearHom F X Y hs ht).finite_iff_of_bijective
    ⟨F.functor.map_injective, F.functor.map_surjective⟩

end
end MaoLuFiniteHom
