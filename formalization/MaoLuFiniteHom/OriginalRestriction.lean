import MaoLuFiniteHom.OriginalScalar
import MaoLuFiniteHom.SemilinearEquivalence
import MaoLuFiniteHom.FiniteRestriction

namespace MaoLuFiniteHom
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuFiniteCohomology
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (D₁ D₂ : DGData k)

theorem original_equivalence_image_scalar_bijective
    (F : Derived (dgAlgebra D₁) ≌ Derived (dgAlgebra D₂)) [F.functor.Additive] :
    Function.Bijective (algebraMap k (End (F.functor.obj
      ((toDerived (dgAlgebra D₁)).obj (regularModule (dgAlgebra D₁)))))) := by
  let X := (toDerived (dgAlgebra D₁)).obj (regularModule (dgAlgebra D₁))
  let e : k ≃+* End (F.functor.obj X) :=
    (RingEquiv.ofBijective (algebraMap k (End X)) (original_regular_scalar_bijective D₁)).trans
      (endomorphismRingEquiv F X)
  letI : IsDomain (End (F.functor.obj X)) := Function.Injective.isDomain e.symm e.symm.injective
  have hX : MaoLuCompact.IsCompact.{1,1,0} (F.functor.obj X) :=
    MaoLuTiltingAction.compact_map_equivalence F (MaoLuTiltingAction.regularDerived_compact _)
  letI : Module.Finite k (End (F.functor.obj X)) :=
    original_compact_hom_finite D₂ _ _ hX hX
  exact scalar_bijective_of_finite_domain _

theorem original_finiteCohomology_equivalence
    (F : Derived (dgAlgebra D₁) ≌ Derived (dgAlgebra D₂))
    [F.functor.Additive] [F.functor.CommShift ℤ]
    (Y : Derived (dgAlgebra D₁)) (hY : finiteCohomology (dgAlgebra D₁) Y) :
    finiteCohomology (dgAlgebra D₂) (F.functor.obj Y) := by
  letI : F.inverse.Additive := F.inverse_additive
  letI : F.symm.functor.Additive := inferInstanceAs (F.inverse.Additive)
  let G := (toDerived (dgAlgebra D₂)).obj (regularModule (dgAlgebra D₂))
  let X := F.inverse.obj G
  have hX : MaoLuCompact.IsCompact.{1,1,0} X :=
    MaoLuTiltingAction.compact_map_equivalence F.symm (MaoLuTiltingAction.regularDerived_compact _)
  have hs : Function.Bijective (algebraMap k (End X)) :=
    original_equivalence_image_scalar_bijective D₂ D₁ F.symm
  have ht : Function.Bijective (algebraMap k (End (F.functor.obj X))) :=
    _root_.bijective_algebraMap_of_linearEquiv
      ((originalRegularScalarLinearEquiv D₂).trans
        (Linear.homCongr k (F.counitIso.app G) (F.counitIso.app G)).symm)
  have hm := (finiteTotalHom_scalarChange_iff F X Y hs ht).1
    (finiteCohomology_compactTotalHom (dgAlgebra D₁) Y hY X hX)
  apply (finiteCohomology_iff_regularTotalHom (dgAlgebra D₂) _).2
  exact (finiteHomSource (k := k) (F.functor.obj Y)).prop_of_iso (F.counitIso.app G) hm

/-- This theorem has no base-field linearity hypothesis on the equivalence. -/
theorem original_finiteCohomology_equivalence_iff
    (F : Derived (dgAlgebra D₁) ≌ Derived (dgAlgebra D₂))
    [F.functor.Additive] [F.functor.CommShift ℤ] (Y : Derived (dgAlgebra D₁)) :
    finiteCohomology (dgAlgebra D₁) Y ↔ finiteCohomology (dgAlgebra D₂) (F.functor.obj Y) := by
  letI : F.inverse.Additive := F.inverse_additive
  letI : F.symm.functor.Additive := inferInstanceAs (F.inverse.Additive)
  letI : F.inverse.CommShift ℤ := F.commShiftInverse ℤ
  letI : F.symm.functor.CommShift ℤ := inferInstanceAs (F.inverse.CommShift ℤ)
  refine ⟨original_finiteCohomology_equivalence D₁ D₂ F Y, fun hY => ?_⟩
  exact (finiteCohomology (dgAlgebra D₁)).prop_of_iso (F.unitIso.app Y).symm
    (original_finiteCohomology_equivalence D₂ D₁ F.symm _ hY)

def originalFiniteCohomologyRestriction
    (F : Derived (dgAlgebra D₁) ≌ Derived (dgAlgebra D₂))
    [F.functor.Additive] [F.functor.CommShift ℤ] :
    (finiteCohomology (dgAlgebra D₁)).FullSubcategory ≌
      (finiteCohomology (dgAlgebra D₂)).FullSubcategory :=
  propertyRestrictionEquivalence _ _ F (original_finiteCohomology_equivalence_iff D₁ D₂ F)

def originalFiniteCohomologyRestrictionForwardComparison
    (F : Derived (dgAlgebra D₁) ≌ Derived (dgAlgebra D₂))
    [F.functor.Additive] [F.functor.CommShift ℤ] :
    (originalFiniteCohomologyRestriction D₁ D₂ F).functor ⋙ (finiteCohomology (dgAlgebra D₂)).ι ≅
      (finiteCohomology (dgAlgebra D₁)).ι ⋙ F.functor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change F.functor.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.functor.map f
    simp only [Category.comp_id, Category.id_comp])

def originalFiniteCohomologyRestrictionInverseComparison
    (F : Derived (dgAlgebra D₁) ≌ Derived (dgAlgebra D₂))
    [F.functor.Additive] [F.functor.CommShift ℤ] :
    (originalFiniteCohomologyRestriction D₁ D₂ F).inverse ⋙ (finiteCohomology (dgAlgebra D₁)).ι ≅
      (finiteCohomology (dgAlgebra D₂)).ι ⋙ F.inverse :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change F.inverse.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.inverse.map f
    simp only [Category.comp_id, Category.id_comp])

end
end MaoLuFiniteHom
