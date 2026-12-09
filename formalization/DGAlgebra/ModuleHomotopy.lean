import DGAlgebra.ModuleCategory
import DGAlgebra.ModuleHom
import Mathlib.CategoryTheory.Quotient.Preadditive

/-! Strict DG maps and A-linear chain homotopies. -/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N P : LeftModule A}

theorem tensorLeft_component (f : M.X ⟶ N.X) (i p q : ℤ) (h : i + p = q) :
    ιTensorObj A.X M.X i p q h ≫ (A.X ◁ f).f q =
      (A.X.X i ◁ f.f p) ≫ ιTensorObj A.X N.X i p q h := by
  change ιMapBifunctor A.X M.X _ _ i p q h ≫
    (mapBifunctorMap (𝟙 A.X) f _ _).f q = _
  rw [ι_mapBifunctorMap]
  simp

/-- The internal module condition is equivalent to homogeneous action compatibility. -/
theorem isModHom_iff_actionComponent (f : M.X ⟶ N.X) :
    IsMod_Hom A.X f ↔ ∀ (i p q : ℤ) (h : i + p = q),
      actionComponent M i p q h ≫ f.f q =
        (A.X.X i ◁ f.f p) ≫ actionComponent N i p q h := by
  constructor
  · intro hf i p q h
    have h' := congrArg (fun k : A.X ⊗ M.X ⟶ N.X =>
      ιTensorObj A.X M.X i p q h ≫ k.f q) hf.smul_hom
    change ιTensorObj A.X M.X i p q h ≫ ((actionMap M).f q ≫ f.f q) =
      ιTensorObj A.X M.X i p q h ≫ ((A.X ◁ f).f q ≫ (actionMap N).f q) at h'
    conv_rhs at h' => rw [← Category.assoc, tensorLeft_component, Category.assoc]
    simpa only [actionComponent, Category.assoc] using h'
  · intro h
    constructor
    apply HomologicalComplex.Hom.ext
    funext q
    apply mapBifunctor.hom_ext (K₁ := A.X) (K₂ := M.X)
      (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
    intro i p hip
    change ιTensorObj A.X M.X i p q hip ≫ ((actionMap M).f q ≫ f.f q) =
      ιTensorObj A.X M.X i p q hip ≫ ((A.X ◁ f).f q ≫ (actionMap N).f q)
    conv_rhs => rw [← Category.assoc, tensorLeft_component, Category.assoc]
    simpa only [actionComponent, Category.assoc] using h i p q hip

/-- Degree-zero A-linearity of a chain map is exactly the internal module condition. -/
theorem isALinear_ofHom_iff (f : M.X ⟶ N.X) :
    IsALinear (M := M) (N := N) (Cochain.ofHom f) ↔ IsMod_Hom A.X f := by
  constructor
  · intro hf
    apply (isModHom_iff_actionComponent f).2
    intro i p q h
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a m
    have h' := Cochain.congr_v (hf i i (by omega) a) p q (by omega)
    have h'' := congrArg (fun k : M.X.X p ⟶ N.X.X q => k m) h'
    simpa [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
      actionCochain, homogeneousAction, ModuleCat.comp_apply] using h''
  · intro hf i t hit a
    simp only [zero_mul, Int.negOnePow_zero, one_smul]
    apply Cochain.ext
    intro p q hpq
    rw [Cochain.comp_v _ _ hit p q q (by omega) (by omega),
      Cochain.comp_v _ _ (by omega) p p q (by omega) (by omega)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    have h' := (isModHom_iff_actionComponent f).1 hf i p q (by omega)
    have h'' := congrArg (fun k : A.X.X i ⊗ M.X.X p ⟶ N.X.X q => k (a ⊗ₜ[R] m)) h'
    simpa [actionCochain, homogeneousAction, ModuleCat.comp_apply] using h''

theorem isALinear_strictMap (f : M ⟶ N) : IsALinear (Cochain.ofHom f.hom) :=
  (isALinear_ofHom_iff f.hom).2 inferInstance

/-- A homotopy must itself be a signed A-linear cochain of degree -1. -/
def ModuleHomotopic (f g : M ⟶ N) : Prop :=
  ∃ s : aLinearCochains M N (-1),
    δ (-1) 0 s.val = Cochain.ofHom f.hom - Cochain.ofHom g.hom

namespace ModuleHomotopic

theorem refl (f : M ⟶ N) : ModuleHomotopic f f := by
  refine ⟨0, ?_⟩
  simp

theorem symm {f g : M ⟶ N} (h : ModuleHomotopic f g) : ModuleHomotopic g f := by
  obtain ⟨s, hs⟩ := h
  refine ⟨-s, ?_⟩
  change δ (-1) 0 (-s.val) = _
  rw [δ_neg, hs]
  abel

theorem trans {f g h : M ⟶ N} (hfg : ModuleHomotopic f g)
    (hgh : ModuleHomotopic g h) : ModuleHomotopic f h := by
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨t, ht⟩ := hgh
  refine ⟨s + t, ?_⟩
  change δ (-1) 0 (s.val + t.val) = _
  rw [δ_add, hs, ht]
  abel

theorem compLeft (f : M ⟶ N) {g h : N ⟶ P} (hgh : ModuleHomotopic g h) :
    ModuleHomotopic (f ≫ g) (f ≫ h) := by
  obtain ⟨s, hs⟩ := hgh
  refine ⟨⟨(Cochain.ofHom f.hom).comp s.val (zero_add (-1)),
    isALinear_comp (isALinear_strictMap f) s.property (zero_add (-1))⟩, ?_⟩
  change δ (-1) 0 ((Cochain.ofHom f.hom).comp s.val (zero_add (-1))) = _
  rw [δ_ofHom_comp, hs]
  simp only [Cochain.comp_sub, Mod_.comp_hom', Cochain.ofHom_comp]

theorem compRight {f g : M ⟶ N} (hfg : ModuleHomotopic f g) (h : N ⟶ P) :
    ModuleHomotopic (f ≫ h) (g ≫ h) := by
  obtain ⟨s, hs⟩ := hfg
  refine ⟨⟨s.val.comp (Cochain.ofHom h.hom) (add_zero (-1)),
    isALinear_comp s.property (isALinear_strictMap h) (add_zero (-1))⟩, ?_⟩
  change δ (-1) 0 (s.val.comp (Cochain.ofHom h.hom) (add_zero (-1))) = _
  rw [δ_comp_ofHom, hs]
  simp only [Cochain.sub_comp, Mod_.comp_hom', Cochain.ofHom_comp]

theorem add {f₁ f₂ g₁ g₂ : M ⟶ N} (hf : ModuleHomotopic f₁ f₂)
    (hg : ModuleHomotopic g₁ g₂) : ModuleHomotopic (f₁ + g₁) (f₂ + g₂) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s + t, ?_⟩
  change δ (-1) 0 (s.val + t.val) = _
  rw [δ_add, hs, ht]
  simp only [leftModule_add_hom, Cochain.ofHom_add]
  abel

/-- Forgetting A-linearity gives the usual homotopy of underlying complexes. -/
theorem underlying {f g : M ⟶ N} (h : ModuleHomotopic f g) :
    Nonempty (Homotopy f.hom g.hom) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨(Cochain.equivHomotopy _ _).symm ⟨s.val, ?_⟩⟩
  rw [hs, sub_add_cancel]

theorem homologyMap_eq {f g : M ⟶ N} (h : ModuleHomotopic f g) (n : ℤ) :
    homologyMap f.hom n = homologyMap g.hom n := by
  obtain ⟨h'⟩ := h.underlying
  exact h'.homologyMap_eq n

theorem quasiIso_iff {f g : M ⟶ N} (h : ModuleHomotopic f g) :
    IsQuasiIso f ↔ IsQuasiIso g := by
  obtain ⟨h'⟩ := h.underlying
  exact quasiIso_iff_of_homotopy h'

end ModuleHomotopic

variable (A)

def moduleHomotopyRelation : HomRel (LeftModule A) := fun _ _ f g => ModuleHomotopic f g

instance moduleHomotopy_congruence : Congruence (moduleHomotopyRelation A) where
  equivalence := ⟨ModuleHomotopic.refl, ModuleHomotopic.symm, ModuleHomotopic.trans⟩
  compLeft := ModuleHomotopic.compLeft
  compRight := fun h hfg => ModuleHomotopic.compRight hfg h

/-- The actual homotopy category of DG A-modules. -/
def ModuleHomotopyCategory := CategoryTheory.Quotient (moduleHomotopyRelation A)

instance : Category (ModuleHomotopyCategory A) :=
  inferInstanceAs (Category (CategoryTheory.Quotient (moduleHomotopyRelation A)))

instance moduleHomotopyPreadditive : Preadditive (ModuleHomotopyCategory A) :=
  CategoryTheory.Quotient.preadditive (moduleHomotopyRelation A)
    (fun {_ _} _ _ _ _ hf hg => ModuleHomotopic.add hf hg)

/-- Projection from strict DG module maps to their A-linear homotopy classes. -/
def toModuleHomotopy : LeftModule A ⥤ ModuleHomotopyCategory A :=
  CategoryTheory.Quotient.functor (moduleHomotopyRelation A)

instance toModuleHomotopy_additive : (toModuleHomotopy A).Additive :=
  CategoryTheory.Quotient.functor_additive (moduleHomotopyRelation A)
    (fun {_ _} _ _ _ _ hf hg => ModuleHomotopic.add hf hg)

instance toModuleHomotopy_full : (toModuleHomotopy A).Full :=
  inferInstanceAs ((CategoryTheory.Quotient.functor (moduleHomotopyRelation A)).Full)

/-- The quotient identifies exactly A-linear homotopic maps. -/
theorem toModuleHomotopy_map_eq_iff {M N : LeftModule A} (f g : M ⟶ N) :
    (toModuleHomotopy A).map f = (toModuleHomotopy A).map g ↔ ModuleHomotopic f g :=
  CategoryTheory.Quotient.functor_map_eq_iff (moduleHomotopyRelation A) f g

end DGAlgebra
