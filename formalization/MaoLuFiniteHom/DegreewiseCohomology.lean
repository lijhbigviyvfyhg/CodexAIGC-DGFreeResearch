import MaoLuFiniteHom.DegreewiseHom
import MaoLuFiniteHom.CompactCriterion

namespace MaoLuFiniteHom
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DGAlgebra HomologicalComplex
open scoped ZeroObject
noncomputable section
variable {k : Type} [Field k] (A : DGAlgebra.Algebra k)

def degreewiseCohomology : ObjectProperty (Derived A) :=
  fun Y => ∀ n : ℤ, Module.Finite k ((derivedCohomology A n).obj Y)

instance degreewiseCohomology_isoClosed : (degreewiseCohomology A).IsClosedUnderIsomorphisms where
  of_iso e hX n := by
    letI := hX n
    exact Module.Finite.equiv ((derivedCohomology A n).mapIso e).toLinearEquiv

instance degreewiseCohomology_zero : (degreewiseCohomology A).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun n =>
    MaoLuFiniteCohomology.finite_module_of_isZero _
      ((derivedCohomology A n).map_isZero (isZero_zero _))⟩

instance degreewiseCohomology_shift : (degreewiseCohomology A).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨by
    intro X hX n
    letI := hX (n + a)
    exact Module.Finite.equiv
      ((MaoLuFiniteCohomology.derivedCohomologyShiftIso A a n).app X).symm.toLinearEquiv⟩

instance degreewiseCohomology_triangulated : (degreewiseCohomology A).IsTriangulated where
  ext₂' T hT h1 h3 := by
    apply (degreewiseCohomology A).le_isoClosure
    intro n
    exact finite_middle_exact _ ((derivedCohomology A n).map_distinguished_exact T hT) (h1 n) (h3 n)

theorem degreewiseCohomology_retract {X Y : Derived A} (j : X ⟶ Y) (r : Y ⟶ X)
    (h : j ≫ r = 𝟙 X) (hY : degreewiseCohomology A Y) : degreewiseCohomology A X := by
  intro n
  letI := hY n
  apply Module.Finite.of_injective ((derivedCohomology A n).map j).hom
  have he : (derivedCohomology A n).map j ≫ (derivedCohomology A n).map r =
      𝟙 ((derivedCohomology A n).obj X) := by
    rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]
  intro a b hab
  have ha := congrArg (fun f : (derivedCohomology A n).obj X ⟶ (derivedCohomology A n).obj X => f a) he
  have hb := congrArg (fun f : (derivedCohomology A n).obj X ⟶ (derivedCohomology A n).obj X => f b) he
  exact ha.symm.trans ((congrArg ((derivedCohomology A n).map r) hab).trans hb)

theorem compact_degreewiseCohomology
    (hA : degreewiseCohomology A ((toDerived A).obj (regularModule A)))
    (X : Derived A) (hX : MaoLuCompact.IsCompact.{1,1,0} X) : degreewiseCohomology A X := by
  obtain ⟨Z, hZ, j, r, hjr⟩ := MaoLuFiniteCells.every_compact_DG_finiteCell_retract A X hX
  exact degreewiseCohomology_retract A j r hjr
    (hZ (degreewiseCohomology A) inferInstance inferInstance hA)

theorem degreewiseCohomology_compactHom (Y : Derived A) (hY : degreewiseCohomology A Y)
    (X : Derived A) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    degreewiseFiniteHom (k := k) X Y := by
  obtain ⟨Z, hZ, j, r, hjr⟩ := MaoLuFiniteCells.every_compact_DG_finiteCell_retract A X hX
  apply degreewiseFiniteHom_retract Y j r hjr
  apply hZ (degreewiseHomSource (k := k) Y) inferInstance inferInstance
  intro n
  letI := hY n
  exact Module.Finite.equiv (regularDerivedCohomologyEquiv A Y n)

theorem compact_hom_finite
    (hA : degreewiseCohomology A ((toDerived A).obj (regularModule A)))
    (X Y : Derived A) (hX : MaoLuCompact.IsCompact.{1,1,0} X)
    (hY : MaoLuCompact.IsCompact.{1,1,0} Y) : Module.Finite k (X ⟶ Y) := by
  letI := degreewiseCohomology_compactHom A Y (compact_degreewiseCohomology A hA Y hY) X hX 0
  exact Module.Finite.equiv
    (Linear.homCongr k (Iso.refl X) ((shiftFunctorZero (Derived A) ℤ).app Y))

end
end MaoLuFiniteHom
