import DGAlgebra.ModuleResolvingLocalization

/-! Fully faithful resolving subcategories and computations using individual resolutions. -/

universe u

open CategoryTheory Limits

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

abbrev KInjectiveCategory := (homotopyKInjective A).FullSubcategory

abbrev KProjectiveCategory := (homotopyKProjective A).FullSubcategory

def kInjectiveToDerived : KInjectiveCategory A ⥤ HomotopyDerived A :=
  (homotopyKInjective A).ι ⋙ homotopyToDerived A

def kProjectiveToDerived : KProjectiveCategory A ⥤ HomotopyDerived A :=
  (homotopyKProjective A).ι ⋙ homotopyToDerived A

instance kInjectiveToDerived_full : (kInjectiveToDerived A).Full where
  map_surjective {_X Y} := (homotopyToDerived_map_bijective_of_KInjective A Y.property).2

instance kInjectiveToDerived_faithful : (kInjectiveToDerived A).Faithful where
  map_injective {_X Y} := (homotopyToDerived_map_bijective_of_KInjective A Y.property).1

instance kProjectiveToDerived_full : (kProjectiveToDerived A).Full where
  map_surjective {X _Y} := (homotopyToDerived_map_bijective_of_KProjective A X.property).2

instance kProjectiveToDerived_faithful : (kProjectiveToDerived A).Faithful where
  map_injective {X _Y} := (homotopyToDerived_map_bijective_of_KProjective A X.property).1

theorem homotopyKInjective_quasiIso_iff_isIso {I J : ModuleHomotopyCategory A}
    (hI : homotopyKInjective A I) (hJ : homotopyKInjective A J) (s : I ⟶ J) :
    homotopyQuasiIsomorphisms A s ↔ IsIso s := by
  constructor
  · intro hs
    obtain ⟨t, ht, _⟩ := homotopyKInjective_quasiIso_retraction A hI s hs
    have ht' : t ≫ s = 𝟙 J := by
      apply (homotopyKInjective_precomp_bijective A hJ s hs).1
      simp only [← Category.assoc, ht, Category.id_comp, Category.comp_id]
    exact ⟨⟨t, ht, ht'⟩⟩
  · intro hs
    letI := hs
    intro n
    infer_instance

theorem homotopyKProjective_quasiIso_iff_isIso {P Q : ModuleHomotopyCategory A}
    (hP : homotopyKProjective A P) (hQ : homotopyKProjective A Q) (s : P ⟶ Q) :
    homotopyQuasiIsomorphisms A s ↔ IsIso s := by
  constructor
  · intro hs
    obtain ⟨t, ht, _⟩ := homotopyKProjective_quasiIso_section A hQ s hs
    have ht' : s ≫ t = 𝟙 P := by
      apply (homotopyKProjective_postcomp_bijective A hP s hs).1
      simp only [Category.assoc, ht, Category.id_comp, Category.comp_id]
    exact ⟨⟨t, ht', ht⟩⟩
  · intro hs
    letI := hs
    intro n
    infer_instance

def KInjectiveResolution.derivedIso {M : LeftModule A} (ρ : KInjectiveResolution M) :
    (strictToHomotopyDerived A).obj M ≅ (strictToHomotopyDerived A).obj ρ.target := by
  haveI := (strictToHomotopyDerived_map_isIso_iff A ρ.map).2 ρ.quasiIso
  exact asIso ((strictToHomotopyDerived A).map ρ.map)

def KProjectiveResolution.derivedIso {M : LeftModule A} (ρ : KProjectiveResolution M) :
    (strictToHomotopyDerived A).obj ρ.source ≅ (strictToHomotopyDerived A).obj M := by
  haveI := (strictToHomotopyDerived_map_isIso_iff A ρ.map).2 ρ.quasiIso
  exact asIso ((strictToHomotopyDerived A).map ρ.map)

def KInjectiveResolution.homEquiv {N : LeftModule A} (ρ : KInjectiveResolution N)
    (M : LeftModule A) :
    ((toModuleHomotopy A).obj M ⟶ (toModuleHomotopy A).obj ρ.target) ≃ₗ[R]
      ((strictToHomotopyDerived A).obj M ⟶ (strictToHomotopyDerived A).obj N) :=
  (homotopyKInjectiveDerivedHomEquiv A ((isKInjective_iff ρ.target).1 ρ.injective)).trans
    (Linear.homCongr R (Iso.refl _) (ρ.derivedIso A).symm)

def KProjectiveResolution.homEquiv {M : LeftModule A} (ρ : KProjectiveResolution M)
    (N : LeftModule A) :
    ((toModuleHomotopy A).obj ρ.source ⟶ (toModuleHomotopy A).obj N) ≃ₗ[R]
      ((strictToHomotopyDerived A).obj M ⟶ (strictToHomotopyDerived A).obj N) :=
  (homotopyKProjectiveDerivedHomEquiv A ((isKProjective_iff ρ.source).1 ρ.projective)).trans
    (Linear.homCongr R (ρ.derivedIso A) (Iso.refl _))

theorem kInjectiveToDerived_essSurj (h : HasEnoughKInjectives A) :
    (kInjectiveToDerived A).EssSurj where
  mem_essImage X := by
    rcases hM : (homotopyToDerived A).objPreimage X with ⟨M⟩
    obtain ⟨ρ⟩ := h M
    refine ⟨⟨(toModuleHomotopy A).obj ρ.target,
      (isKInjective_iff ρ.target).1 ρ.injective⟩, ⟨?_⟩⟩
    refine (ρ.derivedIso A).symm ≪≫ ?_
    simpa only [hM] using (homotopyToDerived A).objObjPreimageIso X

theorem kProjectiveToDerived_essSurj (h : HasEnoughKProjectives A) :
    (kProjectiveToDerived A).EssSurj where
  mem_essImage X := by
    rcases hM : (homotopyToDerived A).objPreimage X with ⟨M⟩
    obtain ⟨ρ⟩ := h M
    refine ⟨⟨(toModuleHomotopy A).obj ρ.source,
      (isKProjective_iff ρ.source).1 ρ.projective⟩, ⟨?_⟩⟩
    refine ρ.derivedIso A ≪≫ ?_
    simpa only [hM] using (homotopyToDerived A).objObjPreimageIso X

def kInjectiveDerivedEquivalence (h : HasEnoughKInjectives A) :
    KInjectiveCategory A ≌ HomotopyDerived A := by
  letI := kInjectiveToDerived_essSurj A h
  letI : (kInjectiveToDerived A).IsEquivalence := {}
  exact (kInjectiveToDerived A).asEquivalence

def kProjectiveDerivedEquivalence (h : HasEnoughKProjectives A) :
    KProjectiveCategory A ≌ HomotopyDerived A := by
  letI := kProjectiveToDerived_essSurj A h
  letI : (kProjectiveToDerived A).IsEquivalence := {}
  exact (kProjectiveToDerived A).asEquivalence

end DGAlgebra
