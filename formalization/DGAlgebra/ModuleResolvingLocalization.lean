import DGAlgebra.ModuleResolvingSubcategory
import DGAlgebra.DerivedLinear

/-! Morphisms to K-injectives and from K-projectives can be computed before localization. -/

universe u

open CategoryTheory Limits
open CategoryTheory.Pretriangulated

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

theorem homotopyKInjective_precomp_bijective {I X Y : ModuleHomotopyCategory A}
    (hI : homotopyKInjective A I) (s : X ⟶ Y) (hs : homotopyQuasiIsomorphisms A s) :
    Function.Bijective (fun f : Y ⟶ I => s ≫ f) := by
  rw [homotopyQuasiIsomorphisms_eq_acyclic_trW] at hs
  constructor
  · intro f g hfg
    change s ≫ f = s ≫ g at hfg
    obtain ⟨Z, b, c, hT, hZ⟩ := hs
    have h : s ≫ (f - g) = 0 := by rw [Preadditive.comp_sub, hfg, sub_self]
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ (Triangle.mk s b c) hT (f - g) h
    have : f - g = 0 := by rw [hk, (hI Z hZ).elim k 0, comp_zero]
    exact sub_eq_zero.1 this
  · intro f
    obtain ⟨Z, b, c, hT, hZ⟩ := ((moduleAcyclic A).trW_iff' s).1 hs
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ (Triangle.mk b s c) hT f
      ((hI Z hZ).elim _ _)
    exact ⟨g, hg.symm⟩

theorem homotopyKProjective_postcomp_bijective {P X Y : ModuleHomotopyCategory A}
    (hP : homotopyKProjective A P) (s : X ⟶ Y) (hs : homotopyQuasiIsomorphisms A s) :
    Function.Bijective (fun f : P ⟶ X => f ≫ s) := by
  rw [homotopyQuasiIsomorphisms_eq_acyclic_trW] at hs
  constructor
  · intro f g hfg
    change f ≫ s = g ≫ s at hfg
    obtain ⟨Z, b, c, hT, hZ⟩ := ((moduleAcyclic A).trW_iff' s).1 hs
    have h : (f - g) ≫ s = 0 := by rw [Preadditive.sub_comp, hfg, sub_self]
    obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ (Triangle.mk b s c) hT (f - g) h
    have : f - g = 0 := by rw [hk, (hP Z hZ).elim k 0, zero_comp]
    exact sub_eq_zero.1 this
  · intro f
    obtain ⟨Z, b, c, hT, hZ⟩ := hs
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ (Triangle.mk s b c) hT f
      ((hP Z hZ).elim _ _)
    exact ⟨g, hg.symm⟩

theorem homotopyKInjective_quasiIso_retraction {I M : ModuleHomotopyCategory A}
    (hI : homotopyKInjective A I) (s : I ⟶ M) (hs : homotopyQuasiIsomorphisms A s) :
    ∃! t : M ⟶ I, s ≫ t = 𝟙 I := by
  obtain ⟨t, ht⟩ := (homotopyKInjective_precomp_bijective A hI s hs).2 (𝟙 I)
  exact ⟨t, ht, fun t' ht' => (homotopyKInjective_precomp_bijective A hI s hs).1
    (ht'.trans ht.symm)⟩

theorem homotopyKProjective_quasiIso_section {P M : ModuleHomotopyCategory A}
    (hP : homotopyKProjective A P) (s : M ⟶ P) (hs : homotopyQuasiIsomorphisms A s) :
    ∃! t : P ⟶ M, t ≫ s = 𝟙 P := by
  obtain ⟨t, ht⟩ := (homotopyKProjective_postcomp_bijective A hP s hs).2 (𝟙 P)
  exact ⟨t, ht, fun t' ht' => (homotopyKProjective_postcomp_bijective A hP s hs).1
    (ht'.trans ht.symm)⟩

theorem homotopyToDerived_map_bijective_of_KInjective {M I : ModuleHomotopyCategory A}
    (hI : homotopyKInjective A I) :
    Function.Bijective ((homotopyToDerived A).map :
      (M ⟶ I) → ((homotopyToDerived A).obj M ⟶ (homotopyToDerived A).obj I)) := by
  constructor
  · intro f g hfg
    obtain ⟨M', s, hs, h⟩ := (MorphismProperty.map_eq_iff_precomp
      (homotopyToDerived A) (homotopyQuasiIsomorphisms A) f g).1 hfg
    exact (homotopyKInjective_precomp_bijective A hI s hs).1 h
  · intro f
    obtain ⟨N, a, s, hs, h⟩ := homotopyDerived_leftFraction A f
    obtain ⟨t, ht, _⟩ := homotopyKInjective_quasiIso_retraction A hI s hs
    refine ⟨a ≫ t, ?_⟩
    rw [Functor.map_comp, ← h, Category.assoc, ← Functor.map_comp, ht,
      CategoryTheory.Functor.map_id, Category.comp_id]

theorem homotopyToDerived_map_bijective_of_KProjective {P M : ModuleHomotopyCategory A}
    (hP : homotopyKProjective A P) :
    Function.Bijective ((homotopyToDerived A).map :
      (P ⟶ M) → ((homotopyToDerived A).obj P ⟶ (homotopyToDerived A).obj M)) := by
  constructor
  · intro f g hfg
    obtain ⟨M', s, hs, h⟩ := (MorphismProperty.map_eq_iff_postcomp
      (homotopyToDerived A) (homotopyQuasiIsomorphisms A) f g).1 hfg
    exact (homotopyKProjective_postcomp_bijective A hP s hs).1 h
  · intro f
    obtain ⟨N, s, a, hs, h⟩ := homotopyDerived_rightFraction A f
    obtain ⟨t, ht, _⟩ := homotopyKProjective_quasiIso_section A hP s hs
    refine ⟨t ≫ a, ?_⟩
    rw [Functor.map_comp, ← h, ← Category.assoc, ← Functor.map_comp, ht,
      CategoryTheory.Functor.map_id, Category.id_comp]

def homotopyKInjectiveDerivedHomEquiv {M I : ModuleHomotopyCategory A}
    (hI : homotopyKInjective A I) :
    (M ⟶ I) ≃ₗ[R] ((homotopyToDerived A).obj M ⟶ (homotopyToDerived A).obj I) :=
  LinearEquiv.ofBijective
    { toFun := (homotopyToDerived A).map
      map_add' := fun _ _ => Functor.map_add _
      map_smul' := fun _ _ => Functor.map_smul _ _ _ }
    (homotopyToDerived_map_bijective_of_KInjective A hI)

def homotopyKProjectiveDerivedHomEquiv {P M : ModuleHomotopyCategory A}
    (hP : homotopyKProjective A P) :
    (P ⟶ M) ≃ₗ[R] ((homotopyToDerived A).obj P ⟶ (homotopyToDerived A).obj M) :=
  LinearEquiv.ofBijective
    { toFun := (homotopyToDerived A).map
      map_add' := fun _ _ => Functor.map_add _
      map_smul' := fun _ _ => Functor.map_smul _ _ _ }
    (homotopyToDerived_map_bijective_of_KProjective A hP)

end DGAlgebra
