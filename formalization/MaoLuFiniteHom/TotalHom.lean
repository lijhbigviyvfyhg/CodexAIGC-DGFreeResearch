import MaoLuFiniteCohomology
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.RingTheory.Finiteness.Finsupp

namespace MaoLuFiniteHom
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
noncomputable section
universe u v w z
variable {k : Type} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear k]

/-- Finite-dimensional shifted Hom spaces in finitely many degrees. -/
def finiteTotalHom (X Y : C) : Prop :=
  (∀ n : ℤ, Module.Finite k (X ⟶ Y⟦n⟧)) ∧
    Set.Finite {n : ℤ | ¬ Subsingleton (X ⟶ Y⟦n⟧)}

theorem equiv_subsingleton_iff {V W : Type*} (e : V ≃ W) :
    Subsingleton V ↔ Subsingleton W :=
  ⟨fun h => ⟨fun x y => e.symm.injective (h.elim _ _)⟩,
    fun h => ⟨fun x y => e.injective (h.elim _ _)⟩⟩

def fullyFaithfulLinearHomEquiv {D : Type w} [Category.{z} D] [Preadditive D] [Linear k D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive] [F.Linear k] (X Y : C) :
    (X ⟶ Y) ≃ₗ[k] (F.obj X ⟶ F.obj Y) :=
  LinearEquiv.ofBijective {
    toFun := F.map
    map_add' := fun _ _ => F.map_add
    map_smul' := fun r f => F.map_smul r f } ⟨F.map_injective, F.map_surjective⟩

def shiftedSourceHomEquiv (X Y : C) (a n : ℤ) :
    (X⟦a⟧ ⟶ Y⟦n⟧) ≃ₗ[k] (X ⟶ Y⟦n - a⟧) :=
  (fullyFaithfulLinearHomEquiv (shiftFunctor C (-a)) _ _).trans
    (Linear.homCongr k ((shiftFunctorCompIsoId C a (-a) (by simp)).app X)
      ((shiftFunctorAdd' C n (-a) (n - a) (by omega)).symm.app Y))

def finiteHomSource (Y : C) : ObjectProperty C := fun X => finiteTotalHom (k := k) X Y

instance finiteHomSource_isoClosed (Y : C) : (finiteHomSource (k := k) Y).IsClosedUnderIsomorphisms where
  of_iso e hX := by
    refine ⟨fun n => ?_, hX.2.subset ?_⟩
    · letI := hX.1 n
      exact Module.Finite.equiv (Linear.homCongr k e (Iso.refl _))
    · intro n hn hz
      exact hn ((equiv_subsingleton_iff (e.homCongr (Iso.refl _))).1 hz)

instance finiteHomSource_zero (Y : C) : (finiteHomSource (k := k) Y).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, by
    have hz (n : ℤ) : Subsingleton ((0 : C) ⟶ Y⟦n⟧) :=
      ⟨fun f g => (isZero_zero C).eq_of_src f g⟩
    refine ⟨fun n => ?_, Set.finite_empty.subset ?_⟩
    · letI := hz n
      infer_instance
    · intro n hn
      exact (hn (hz n)).elim⟩

instance finiteHomSource_shift (Y : C) : (finiteHomSource (k := k) Y).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨by
    intro X hX
    refine ⟨fun n => ?_, ?_⟩
    · letI := hX.1 (n - a)
      exact Module.Finite.equiv (shiftedSourceHomEquiv (k := k) X Y a n).symm
    · have hinj : Function.Injective (fun n : ℤ => n - a) := by
        intro i j hij
        have h := congrArg (fun z : ℤ => z + a) hij
        simpa only [sub_add_cancel] using h
      apply (hX.2.preimage hinj.injOn).subset
      intro n hn hz
      exact hn ((equiv_subsingleton_iff (shiftedSourceHomEquiv (k := k) X Y a n).toEquiv).2 hz)⟩

def triangleHomSequence (T : Triangle C) (hT : T ∈ distTriang C) (Y : C) :
    ShortComplex (ModuleCat.{v} k) :=
  ShortComplex.moduleCatMk (Linear.leftComp k Y T.mor₂) (Linear.leftComp k Y T.mor₁) (by
    apply LinearMap.ext
    intro f
    change T.mor₁ ≫ (T.mor₂ ≫ f) = 0
    rw [← Category.assoc, comp_distTriang_mor_zero₁₂ T hT, zero_comp])

theorem triangleHomSequence_exact (T : Triangle C) (hT : T ∈ distTriang C) (Y : C) :
    (triangleHomSequence (k := k) T hT Y).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro f hf
  obtain ⟨g, hg⟩ := T.yoneda_exact₂ hT f hf
  exact ⟨g, hg.symm⟩

theorem finite_middle_exact (S : ShortComplex (ModuleCat.{v} k)) (hS : S.Exact)
    (h1 : Module.Finite k S.X₁) (h3 : Module.Finite k S.X₃) : Module.Finite k S.X₂ := by
  letI := h1
  letI := h3
  constructor
  apply Submodule.fg_of_fg_map_of_fg_inf_ker S.g.hom
  · exact IsNoetherian.noetherian _
  · rw [top_inf_eq, ← hS.moduleCat_range_eq_ker, ← Submodule.map_top]
    exact (Module.Finite.fg_top (R := k) (M := S.X₁)).map S.f.hom

instance finiteHomSource_triangulated (Y : C) : (finiteHomSource (k := k) Y).IsTriangulated where
  ext₂' T hT h1 h3 := by
    apply (finiteHomSource (k := k) Y).le_isoClosure
    refine ⟨fun n => finite_middle_exact _ (triangleHomSequence_exact T hT (Y⟦n⟧)) (h3.1 n) (h1.1 n),
      (h1.2.union h3.2).subset ?_⟩
    intro n hn
    by_contra h
    have hz1 : Subsingleton (T.obj₁ ⟶ Y⟦n⟧) := by simpa using (not_or.mp h).1
    have hz3 : Subsingleton (T.obj₃ ⟶ Y⟦n⟧) := by simpa using (not_or.mp h).2
    have hz : IsZero (ModuleCat.of k (T.obj₂ ⟶ Y⟦n⟧)) := (triangleHomSequence_exact (k := k) T hT (Y⟦n⟧)).isZero_X₂
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact congrArg (fun z => T.mor₂ ≫ z) (hz3.elim x 0) |>.trans comp_zero)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact hz1.elim _ _)
    exact hn (ModuleCat.isZero_iff_subsingleton.1 hz)

theorem finiteTotalHom_retract {X W : C} (Y : C) (j : X ⟶ W) (r : W ⟶ X)
    (hr : j ≫ r = 𝟙 X) (hW : finiteTotalHom (k := k) W Y) :
    finiteTotalHom (k := k) X Y := by
  have hinj (n : ℤ) : Function.Injective (Linear.leftComp k (Y⟦n⟧) r) := by
    intro f g hfg
    have h := congrArg (fun z : W ⟶ Y⟦n⟧ => j ≫ z) hfg
    change j ≫ (r ≫ f) = j ≫ (r ≫ g) at h
    simpa only [← Category.assoc, hr, Category.id_comp] using h
  refine ⟨fun n => ?_, hW.2.subset ?_⟩
  · letI := hW.1 n
    exact Module.Finite.of_injective (Linear.leftComp k (Y⟦n⟧) r) (hinj n)
  · intro n hn hz
    letI := hz
    exact hn (Function.Injective.subsingleton (hinj n))

theorem finiteTotalHom_targetIso (X : C) {Y Z : C} (e : Y ≅ Z)
    (hY : finiteTotalHom (k := k) X Y) : finiteTotalHom (k := k) X Z := by
  have he (n : ℤ) := Linear.homCongr k (Iso.refl X) ((shiftFunctor C n).mapIso e)
  refine ⟨fun n => ?_, hY.2.subset ?_⟩
  · letI := hY.1 n
    exact Module.Finite.equiv (he n)
  · intro n hn hz
    exact hn ((equiv_subsingleton_iff (he n).toEquiv).1 hz)

theorem finiteTotalHom_targetIso_iff (X : C) {Y Z : C} (e : Y ≅ Z) :
    finiteTotalHom (k := k) X Y ↔ finiteTotalHom (k := k) X Z :=
  ⟨finiteTotalHom_targetIso X e, finiteTotalHom_targetIso X e.symm⟩

end
end MaoLuFiniteHom

