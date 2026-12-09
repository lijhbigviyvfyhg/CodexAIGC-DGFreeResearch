import MaoLuKoszulGenerators
import Mathlib.RingTheory.Finiteness.Finsupp

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DGAlgebra HomologicalComplex
open scoped ZeroObject
noncomputable section
variable {k : Type} [Field k] (A : DGAlgebra.Algebra k)

/-- Actual total finite-dimensional cohomology, independent of a generated
subcategory or a choice of Koszul duality. -/
def finiteCohomology : ObjectProperty (Derived A) := fun X =>
  (∀ n : ℤ, Module.Finite k ((derivedCohomology A n).obj X)) ∧
    Set.Finite {n : ℤ | ¬ IsZero ((derivedCohomology A n).obj X)}

theorem finite_module_of_isZero (V : ModuleCat k) (hV : IsZero V) : Module.Finite k V := by
  letI : Subsingleton V := ModuleCat.isZero_iff_subsingleton.1 hV
  infer_instance

theorem finite_middle_of_exact (S : ShortComplex (ModuleCat k)) (hS : S.Exact)
    (h1 : Module.Finite k S.X₁) (h3 : Module.Finite k S.X₃) : Module.Finite k S.X₂ := by
  letI := h1
  letI := h3
  constructor
  apply Submodule.fg_of_fg_map_of_fg_inf_ker S.g.hom
  · exact IsNoetherian.noetherian _
  · rw [top_inf_eq, ← hS.moduleCat_range_eq_ker, ← Submodule.map_top]
    exact (Module.Finite.fg_top (R := k) (M := S.X₁)).map S.f.hom

instance finiteCohomology_isoClosed : (finiteCohomology A).IsClosedUnderIsomorphisms where
  of_iso e hX := by
    refine ⟨fun n => ?_, hX.2.subset ?_⟩
    · letI := hX.1 n
      exact Module.Finite.equiv ((derivedCohomology A n).mapIso e).toLinearEquiv
    · intro n hn hz
      exact hn (hz.of_iso ((derivedCohomology A n).mapIso e).symm)

instance finiteCohomology_zero : (finiteCohomology A).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, by
    refine ⟨fun n => finite_module_of_isZero _ ((derivedCohomology A n).map_isZero (isZero_zero _)), ?_⟩
    convert Set.finite_empty
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact (derivedCohomology A n).map_isZero (isZero_zero _)⟩

def derivedCohomologyShiftPreIso (n q : ℤ) :
    toDerived A ⋙ (shiftFunctor (Derived A) n ⋙ derivedCohomology A q) ≅
      toDerived A ⋙ derivedCohomology A (q + n) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((toDerived A).commShiftIso n).symm (derivedCohomology A q) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (shiftFunctor (LeftModule A) n) (derivedCohomologyFactors A q) ≪≫
    moduleCohomologyShiftIso A n q ≪≫ (derivedCohomologyFactors A (q + n)).symm

def derivedCohomologyShiftIso (n q : ℤ) :
    shiftFunctor (Derived A) n ⋙ derivedCohomology A q ≅ derivedCohomology A (q + n) :=
  Localization.liftNatIso (toDerived A) (quasiIsomorphisms A) _ _ _ _
    (derivedCohomologyShiftPreIso A n q)

instance finiteCohomology_shift : (finiteCohomology A).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨by
    intro X hX
    refine ⟨fun q => ?_, ?_⟩
    · letI := hX.1 (q + n)
      exact Module.Finite.equiv ((derivedCohomologyShiftIso A n q).app X).symm.toLinearEquiv
    · apply (hX.2.preimage (f := fun q : ℤ => q + n) (fun _ _ _ _ h => add_right_cancel h)).subset
      intro q hq hz
      exact hq (hz.of_iso ((derivedCohomologyShiftIso A n q).app X))⟩

theorem finiteCohomology_triangle_middle (T : Triangle (Derived A)) (hT : T ∈ distTriang _)
    (h1 : finiteCohomology A T.obj₁) (h3 : finiteCohomology A T.obj₃) :
    finiteCohomology A T.obj₂ := by
  refine ⟨fun n => ?_, (h1.2.union h3.2).subset ?_⟩
  · exact finite_middle_of_exact _ ((derivedCohomology A n).map_distinguished_exact T hT) (h1.1 n) (h3.1 n)
  · intro n hn
    by_contra h
    have hz1 : IsZero ((derivedCohomology A n).obj T.obj₁) := by simpa using (not_or.mp h).1
    have hz3 : IsZero ((derivedCohomology A n).obj T.obj₃) := by simpa using (not_or.mp h).2
    exact hn (((derivedCohomology A n).map_distinguished_exact T hT).isZero_X₂
      (hz1.eq_of_src _ _) (hz3.eq_of_tgt _ _))

instance finiteCohomology_triangulated : (finiteCohomology A).IsTriangulated where
  ext₂' T hT h1 h3 := (finiteCohomology A).le_isoClosure _ (finiteCohomology_triangle_middle A T hT h1 h3)

theorem finiteCohomology_retract {X Y : Derived A} (j : X ⟶ Y) (r : Y ⟶ X)
    (h : j ≫ r = 𝟙 X) (hY : finiteCohomology A Y) : finiteCohomology A X := by
  have hj (n : ℤ) : Function.Injective ((derivedCohomology A n).map j) := by
    have he : (derivedCohomology A n).map j ≫ (derivedCohomology A n).map r =
        𝟙 ((derivedCohomology A n).obj X) := by rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]
    intro a b hab
    have ha := congrArg (fun f : (derivedCohomology A n).obj X ⟶ (derivedCohomology A n).obj X => f a) he
    have hb := congrArg (fun f : (derivedCohomology A n).obj X ⟶ (derivedCohomology A n).obj X => f b) he
    exact ha.symm.trans ((congrArg ((derivedCohomology A n).map r) hab).trans hb)
  refine ⟨fun n => ?_, hY.2.subset ?_⟩
  · letI := hY.1 n
    exact Module.Finite.of_injective ((derivedCohomology A n).map j).hom (hj n)
  · intro n hn hzY
    haveI : Subsingleton ((derivedCohomology A n).obj Y) := ModuleCat.isZero_iff_subsingleton.1 hzY
    haveI : Subsingleton ((derivedCohomology A n).obj X) := Function.Injective.subsingleton (hj n)
    exact hn (ModuleCat.isZero_iff_subsingleton.2 inferInstance)

end
end MaoLuFiniteCohomology

