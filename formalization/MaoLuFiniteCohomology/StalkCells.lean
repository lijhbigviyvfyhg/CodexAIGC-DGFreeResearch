import MaoLuFiniteCohomology.TopResidueMap
import MaoLuFiniteCohomology.ShortExactCells
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits DGAlgebra HomologicalComplex
open MaoLuDG MaoLuExt MaoLuDoubleCentralizer MaoLuFiniteCells
noncomputable section
variable {k : Type} [Field k] {D : DGData k}

theorem topResidueMap_mono (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) (x : M.X.X 0) (hx : x ≠ 0) :
    Mono (topResidueMap M hM x) := by
  apply (forgetModule (dgAlgebra D)).mono_of_mono_map
  change Mono (topResidueMap M hM x).hom
  apply mono_of_mono_f
  intro q
  apply (ModuleCat.mono_iff_injective _).2
  intro a b hab
  by_cases hq : q = 0
  · subst q
    apply Subtype.ext
    exact smul_left_injective k hx (by simpa only [topResidueMap_zero] using hab)
  · exact Subtype.ext ((a.property hq).trans (b.property hq).symm)

theorem original_stalkZero_finiteCell (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, q ≠ 0 → IsZero (M.X.X q)) (hfin : Module.Finite k (M.X.X 0)) :
    FiniteCell ((toDerived (dgAlgebra D)).obj (trivialModule D))
      ((toDerived (dgAlgebra D)).obj M) := by
  classical
  have main : ∀ n : ℕ, ∀ M : LeftModule (dgAlgebra D),
      (∀ q : ℤ, q ≠ 0 → IsZero (M.X.X q)) →
      (hfin : Module.Finite k (M.X.X 0)) → Module.finrank k (M.X.X 0) = n →
      FiniteCell ((toDerived (dgAlgebra D)).obj (trivialModule D))
        ((toDerived (dgAlgebra D)).obj M) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro M hM hfin hr
      letI := hfin
      by_cases hz : Subsingleton (M.X.X 0)
      · have hzero : IsZero M := module_isZero_of_components _ M (by
          intro q
          by_cases hq : q = 0
          · subst q
            exact ModuleCat.isZero_iff_subsingleton.2 hz
          · exact hM q hq)
        exact (FiniteCell _).prop_of_isZero ((toDerived _).map_isZero hzero)
      · haveI : Nontrivial (M.X.X 0) := not_subsingleton_iff_nontrivial.1 hz
        obtain ⟨x, hx⟩ := exists_ne (0 : M.X.X 0)
        let habove := fun q : ℤ => fun hq : 0 < q => hM q (ne_of_gt hq)
        let f := topResidueMap M habove x
        letI : Mono f := topResidueMap_mono M habove x hx
        let Q := cokernel f
        let g := cokernel.π f
        letI : Epi (g.hom.f 0) := cokernel_component_epi _ f 0
        have hgs : Function.Surjective (g.hom.f 0) := (ModuleCat.epi_iff_surjective _).1 inferInstance
        have hQfin : Module.Finite k (Q.X.X 0) := Module.Finite.of_surjective (g.hom.f 0).hom hgs
        letI := hQfin
        have hfg : f.hom.f 0 ≫ g.hom.f 0 = 0 :=
          congrArg (fun t : trivialModule D ⟶ Q => t.hom.f 0) (cokernel.condition f)
        have hxg : g.hom.f 0 x = 0 := by
          have hf : f.hom.f 0 (residueOne (k := k)) = x := by
            change (topResidueMap M habove x).hom.f 0 residueOne = x
            rw [topResidueMap_zero]
            exact one_smul k x
          have hh := congrArg (fun t : (trivialModule D).X.X 0 ⟶ Q.X.X 0 => t residueOne) hfg
          change g.hom.f 0 (f.hom.f 0 residueOne) = 0 at hh
          rwa [hf] at hh
        have hkerpos : 0 < Module.finrank k (LinearMap.ker (g.hom.f 0).hom) := by
          apply Module.finrank_pos_iff_exists_ne_zero.2
          exact ⟨⟨x, hxg⟩, fun h => hx (congrArg Subtype.val h)⟩
        have heq := LinearMap.finrank_range_add_finrank_ker (g.hom.f 0).hom
        rw [LinearMap.range_eq_top.2 hgs, _root_.finrank_top] at heq
        change Module.finrank k (Q.X.X 0) + Module.finrank k (LinearMap.ker (g.hom.f 0).hom) =
          Module.finrank k (M.X.X 0) at heq
        rw [hr] at heq
        have hlt : Module.finrank k (Q.X.X 0) < n := by omega
        have hQ := ih _ hlt Q (fun q hq => cokernel_component_zero _ f q (hM q hq)) hQfin rfl
        let S : ShortComplex (LeftModule (dgAlgebra D)) := ShortComplex.mk f g (cokernel.condition f)
        have hS : S.ShortExact := {
          exact := ShortComplex.exact_cokernel f
          mono_f := by change Mono f; infer_instance
          epi_g := by change Epi g; infer_instance }
        exact strictShortExact_property_middle _ (FiniteCell _) S hS (finiteCell_generator _) hQ
  exact main _ M hM hfin rfl

end
end MaoLuFiniteCohomology

