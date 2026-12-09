import DGAlgebra.ModuleDerivedTriangulated

/-! Fractions, vanishing, and cohomological detection of isomorphisms in D(A). -/

universe u

open CategoryTheory Limits
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

theorem homotopyDerived_rightFraction {X Y : ModuleHomotopyCategory A}
    (f : (homotopyToDerived A).obj X ⟶ (homotopyToDerived A).obj Y) :
    ∃ (X' : ModuleHomotopyCategory A) (s : X' ⟶ X) (a : X' ⟶ Y),
      homotopyQuasiIsomorphisms A s ∧
        (homotopyToDerived A).map s ≫ f = (homotopyToDerived A).map a := by
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction
    (homotopyToDerived A) (homotopyQuasiIsomorphisms A) f
  obtain ⟨X', s, hs, a, rfl⟩ := φ.cases
  refine ⟨X', s, a, hs, ?_⟩
  rw [hφ]
  exact (MorphismProperty.RightFraction.mk s hs a).map_s_comp_map
    (homotopyToDerived A) (Localization.inverts (homotopyToDerived A) (homotopyQuasiIsomorphisms A))

theorem homotopyDerived_leftFraction {X Y : ModuleHomotopyCategory A}
    (f : (homotopyToDerived A).obj X ⟶ (homotopyToDerived A).obj Y) :
    ∃ (Y' : ModuleHomotopyCategory A) (a : X ⟶ Y') (s : Y ⟶ Y'),
      homotopyQuasiIsomorphisms A s ∧
        f ≫ (homotopyToDerived A).map s = (homotopyToDerived A).map a := by
  obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction
    (homotopyToDerived A) (homotopyQuasiIsomorphisms A) f
  obtain ⟨Y', a, s, hs, rfl⟩ := φ.cases
  refine ⟨Y', a, s, hs, ?_⟩
  rw [hφ, MorphismProperty.LeftFraction.map_comp_map_s]

theorem strictDerived_rightFraction {M N : LeftModule A}
    (f : (strictToHomotopyDerived A).obj M ⟶ (strictToHomotopyDerived A).obj N) :
    ∃ (M' : LeftModule A) (s : M' ⟶ M) (a : M' ⟶ N),
      IsQuasiIso s ∧ (strictToHomotopyDerived A).map s ≫ f =
        (strictToHomotopyDerived A).map a := by
  obtain ⟨⟨M'⟩, s, a, hs, h⟩ := homotopyDerived_rightFraction A f
  obtain ⟨s, rfl⟩ := (toModuleHomotopy A).map_surjective s
  obtain ⟨a, rfl⟩ := (toModuleHomotopy A).map_surjective a
  exact ⟨M', s, a, (toModuleHomotopy_mem_quasiIso_iff A s).1 hs, h⟩

theorem strictDerived_leftFraction {M N : LeftModule A}
    (f : (strictToHomotopyDerived A).obj M ⟶ (strictToHomotopyDerived A).obj N) :
    ∃ (N' : LeftModule A) (a : M ⟶ N') (s : N ⟶ N'),
      IsQuasiIso s ∧ f ≫ (strictToHomotopyDerived A).map s =
        (strictToHomotopyDerived A).map a := by
  obtain ⟨⟨N'⟩, a, s, hs, h⟩ := homotopyDerived_leftFraction A f
  obtain ⟨s, rfl⟩ := (toModuleHomotopy A).map_surjective s
  obtain ⟨a, rfl⟩ := (toModuleHomotopy A).map_surjective a
  exact ⟨N', a, s, (toModuleHomotopy_mem_quasiIso_iff A s).1 hs, h⟩

theorem homotopyDerived_map_eq_zero_iff {X Y : ModuleHomotopyCategory A} (f : X ⟶ Y) :
    (homotopyToDerived A).map f = 0 ↔
      ∃ (X' : ModuleHomotopyCategory A) (s : X' ⟶ X),
        homotopyQuasiIsomorphisms A s ∧ s ≫ f = 0 := by
  simpa only [Functor.map_zero, Limits.comp_zero, exists_prop] using
    (MorphismProperty.map_eq_iff_precomp (homotopyToDerived A)
      (homotopyQuasiIsomorphisms A) f (0 : X ⟶ Y))

theorem strictDerived_map_eq_zero_iff {M N : LeftModule A} (f : M ⟶ N) :
    (strictToHomotopyDerived A).map f = 0 ↔
      ∃ (M' : LeftModule A) (s : M' ⟶ M),
        IsQuasiIso s ∧ ModuleHomotopic (s ≫ f) 0 := by
  change (homotopyToDerived A).map ((toModuleHomotopy A).map f) = 0 ↔ _
  rw [homotopyDerived_map_eq_zero_iff]
  constructor
  · rintro ⟨⟨M'⟩, s, hs, hsf⟩
    obtain ⟨s, rfl⟩ := (toModuleHomotopy A).map_surjective s
    refine ⟨M', s, (toModuleHomotopy_mem_quasiIso_iff A s).1 hs, ?_⟩
    apply (toModuleHomotopy_map_eq_iff A (s ≫ f) 0).1
    simpa only [Functor.map_comp, Functor.map_zero] using hsf
  · rintro ⟨M', s, hs, hsf⟩
    refine ⟨(toModuleHomotopy A).obj M', (toModuleHomotopy A).map s,
      (toModuleHomotopy_mem_quasiIso_iff A s).2 hs, ?_⟩
    rw [← Functor.map_comp, (toModuleHomotopy_map_eq_iff A _ _).2 hsf, Functor.map_zero]

theorem strictDerived_map_eq_zero_iff_boundary {M N : LeftModule A} (f : M ⟶ N) :
    (strictToHomotopyDerived A).map f = 0 ↔
      ∃ (M' : LeftModule A) (s : M' ⟶ M), IsQuasiIso s ∧
        ∃ t : aLinearCochains M' N (-1), δ (-1) 0 t.val = Cochain.ofHom (s ≫ f).hom := by
  simp only [strictDerived_map_eq_zero_iff, ModuleHomotopic, leftModule_zero_hom,
    Cochain.ofHom_zero, sub_zero]

theorem homotopyDerived_cohomology_detects_isIso_on_images
    {X Y : ModuleHomotopyCategory A}
    (f : (homotopyToDerived A).obj X ⟶ (homotopyToDerived A).obj Y) :
    IsIso f ↔ ∀ n : ℤ, IsIso ((homotopyDerivedCohomology A n).map f) := by
  constructor
  · intro hf n
    letI := hf
    infer_instance
  · intro hf
    obtain ⟨X', s, a, hs, h⟩ := homotopyDerived_rightFraction A f
    letI : IsIso ((homotopyToDerived A).map s) := (homotopyToDerived_map_isIso_iff A s).2 hs
    have ha : homotopyQuasiIsomorphisms A a := by
      intro n
      apply (NatIso.isIso_map_iff (homotopyDerivedCohomologyFactors A n) a).1
      change IsIso ((homotopyDerivedCohomology A n).map ((homotopyToDerived A).map a))
      rw [← h, Functor.map_comp]
      letI := hf n
      infer_instance
    haveI : IsIso ((homotopyToDerived A).map s ≫ f) := by
      rw [h]
      exact (homotopyToDerived_map_isIso_iff A a).2 ha
    exact IsIso.of_isIso_comp_left ((homotopyToDerived A).map s) f

instance homotopyToDerived_essSurj : (homotopyToDerived A).EssSurj :=
  Localization.essSurj (homotopyToDerived A) (homotopyQuasiIsomorphisms A)

theorem homotopyDerived_cohomology_detects_isIso {X Y : HomotopyDerived A} (f : X ⟶ Y) :
    IsIso f ↔ ∀ n : ℤ, IsIso ((homotopyDerivedCohomology A n).map f) := by
  constructor
  · intro hf n
    letI := hf
    infer_instance
  · intro hf
    let eX := (homotopyToDerived A).objObjPreimageIso X
    let eY := (homotopyToDerived A).objObjPreimageIso Y
    have hf' : ∀ n : ℤ,
        IsIso ((homotopyDerivedCohomology A n).map (eX.hom ≫ f ≫ eY.inv)) := by
      intro n
      letI := hf n
      simp only [Functor.map_comp]
      infer_instance
    haveI : IsIso (eX.hom ≫ f ≫ eY.inv) :=
      (homotopyDerived_cohomology_detects_isIso_on_images A _).2 hf'
    haveI : IsIso (f ≫ eY.inv) := IsIso.of_isIso_comp_left eX.hom _
    exact IsIso.of_isIso_comp_right f eY.inv

end DGAlgebra
