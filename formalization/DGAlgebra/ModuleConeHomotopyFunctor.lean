import DGAlgebra.ModuleConeFunctor

/-! Maps of cone triangles for squares that commute up to A-linear homotopy. -/

universe u

open CategoryTheory HomologicalComplex CategoryTheory.Pretriangulated
open CochainComplex CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}
  {M₀ N₀ M₁ N₁ : LeftModule A}

theorem moduleConeHomotopyMap_condition (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (u : M₀ ⟶ M₁) (v : N₀ ⟶ N₁) (s : aLinearCochains M₀ N₁ (-1))
    (hs : δ (-1) 0 s.val = Cochain.ofHom (f₀ ≫ v).hom - Cochain.ofHom (u ≫ f₁).hom) :
    δ (-1) 0 ((Cochain.ofHom u.hom).comp (moduleConeInlCochain f₁).val (zero_add (-1)) +
      s.val.comp (Cochain.ofHom (moduleConeInr f₁).hom) (add_zero (-1))) =
        Cochain.ofHom (f₀ ≫ (v ≫ moduleConeInr f₁)).hom := by
  change δ (-1) 0 ((Cochain.ofHom u.hom).comp (mappingCone.inl f₁.hom) (zero_add (-1)) +
    s.val.comp (Cochain.ofHom (mappingCone.inr f₁.hom)) (add_zero (-1))) = _
  rw [δ_add, δ_ofHom_comp, mappingCone.δ_inl, δ_comp_ofHom, hs, Cochain.sub_comp,
    ← Cochain.ofHom_comp, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp]
  change Cochain.ofHom (u ≫ (f₁ ≫ moduleConeInr f₁)).hom +
    (Cochain.ofHom ((f₀ ≫ v) ≫ moduleConeInr f₁).hom -
      Cochain.ofHom ((u ≫ f₁) ≫ moduleConeInr f₁).hom) =
        Cochain.ofHom (f₀ ≫ (v ≫ moduleConeInr f₁)).hom
  rw [Category.assoc, Category.assoc]
  abel

def moduleConeHomotopyMap (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (u : M₀ ⟶ M₁) (v : N₀ ⟶ N₁) (s : aLinearCochains M₀ N₁ (-1))
    (hs : δ (-1) 0 s.val = Cochain.ofHom (f₀ ≫ v).hom - Cochain.ofHom (u ≫ f₁).hom) :
    moduleCone f₀ ⟶ moduleCone f₁ :=
  moduleConeDesc f₀
    (moduleCochainComp ⟨Cochain.ofHom u.hom, isALinear_strictMap u⟩
        (moduleConeInlCochain f₁) (zero_add (-1)) +
      moduleCochainComp s ⟨Cochain.ofHom (moduleConeInr f₁).hom,
        isALinear_strictMap (moduleConeInr f₁)⟩ (add_zero (-1)))
    (v ≫ moduleConeInr f₁) (moduleConeHomotopyMap_condition f₀ f₁ u v s hs)

@[simp]
theorem moduleConeHomotopyMap_inr (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (u : M₀ ⟶ M₁) (v : N₀ ⟶ N₁) (s : aLinearCochains M₀ N₁ (-1))
    (hs : δ (-1) 0 s.val = Cochain.ofHom (f₀ ≫ v).hom - Cochain.ofHom (u ≫ f₁).hom) :
    moduleConeInr f₀ ≫ moduleConeHomotopyMap f₀ f₁ u v s hs = v ≫ moduleConeInr f₁ :=
  moduleConeInr_desc _ _ _ _

theorem moduleConeHomotopyMap_inl (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (u : M₀ ⟶ M₁) (v : N₀ ⟶ N₁) (s : aLinearCochains M₀ N₁ (-1))
    (hs : δ (-1) 0 s.val = Cochain.ofHom (f₀ ≫ v).hom - Cochain.ofHom (u ≫ f₁).hom) :
    (moduleConeInlCochain f₀).val.comp
        (Cochain.ofHom (moduleConeHomotopyMap f₀ f₁ u v s hs).hom) (add_zero (-1)) =
      (Cochain.ofHom u.hom).comp (moduleConeInlCochain f₁).val (zero_add (-1)) +
        s.val.comp (Cochain.ofHom (moduleConeInr f₁).hom) (add_zero (-1)) :=
  moduleConeInl_desc _ _ _ _

theorem moduleConeHomotopyMap_proj (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (u : M₀ ⟶ M₁) (v : N₀ ⟶ N₁) (s : aLinearCochains M₀ N₁ (-1))
    (hs : δ (-1) 0 s.val = Cochain.ofHom (f₀ ≫ v).hom - Cochain.ofHom (u ≫ f₁).hom) :
    moduleConeHomotopyMap f₀ f₁ u v s hs ≫ moduleConeProj f₁ =
      moduleConeProj f₀ ≫ (moduleShiftFunctor (A := A) 1).map u := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext p
  simp only [Mod_.comp_hom', HomologicalComplex.comp_f, moduleShiftFunctor_map_hom]
  change (moduleConeHomotopyMap f₀ f₁ u v s hs).hom.f p ≫
      homotopyCofiber.fstX f₁.hom p (p + 1) rfl =
    homotopyCofiber.fstX f₀.hom p (p + 1) rfl ≫ u.hom.f (p + 1)
  apply homotopyCofiber.ext_from_X f₀.hom (p + 1) p rfl
  · have hv := Cochain.congr_v (moduleConeHomotopyMap_inl f₀ f₁ u v s hs) (p + 1) p (by omega)
    simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v, Cochain.add_v] at hv
    change homotopyCofiber.inlX f₀.hom (p + 1) p rfl ≫
        (moduleConeHomotopyMap f₀ f₁ u v s hs).hom.f p =
      u.hom.f (p + 1) ≫ homotopyCofiber.inlX f₁.hom (p + 1) p rfl +
        s.val.v (p + 1) p (by omega) ≫ homotopyCofiber.inrX f₁.hom p at hv
    rw [← Category.assoc, hv, Preadditive.add_comp, Category.assoc, Category.assoc,
      homotopyCofiber.inlX_fstX, homotopyCofiber.inrX_fstX,
      Category.comp_id, Limits.comp_zero, add_zero,
      ← Category.assoc, homotopyCofiber.inlX_fstX, Category.id_comp]
  · have hv := congrArg (fun k : N₀ ⟶ moduleCone f₁ => k.hom.f p)
      (moduleConeHomotopyMap_inr f₀ f₁ u v s hs)
    change homotopyCofiber.inrX f₀.hom p ≫ (moduleConeHomotopyMap f₀ f₁ u v s hs).hom.f p =
      v.hom.f p ≫ homotopyCofiber.inrX f₁.hom p at hv
    rw [← Category.assoc, hv, Category.assoc, homotopyCofiber.inrX_fstX,
      ← Category.assoc, homotopyCofiber.inrX_fstX]
    simp

def homotopyStandardTriangleHomotopyMap (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (u : M₀ ⟶ M₁) (v : N₀ ⟶ N₁) (s : aLinearCochains M₀ N₁ (-1))
    (hs : δ (-1) 0 s.val = Cochain.ofHom (f₀ ≫ v).hom - Cochain.ofHom (u ≫ f₁).hom) :
    homotopyStandardTriangle f₀ ⟶ homotopyStandardTriangle f₁ where
  hom₁ := (toModuleHomotopy A).map u
  hom₂ := (toModuleHomotopy A).map v
  hom₃ := (toModuleHomotopy A).map (moduleConeHomotopyMap f₀ f₁ u v s hs)
  comm₁ := by
    change (toModuleHomotopy A).map f₀ ≫ (toModuleHomotopy A).map v =
      (toModuleHomotopy A).map u ≫ (toModuleHomotopy A).map f₁
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact (toModuleHomotopy_map_eq_iff A _ _).2 ⟨s, hs⟩
  comm₂ := by
    change (toModuleHomotopy A).map (moduleConeInr f₀) ≫
      (toModuleHomotopy A).map (moduleConeHomotopyMap f₀ f₁ u v s hs) =
        (toModuleHomotopy A).map v ≫ (toModuleHomotopy A).map (moduleConeInr f₁)
    rw [← Functor.map_comp, moduleConeHomotopyMap_inr, Functor.map_comp]
  comm₃ := by
    change ((toModuleHomotopy A).map (moduleConeProj f₀) ≫
      ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app M₀) ≫
        (CategoryTheory.shiftFunctor (ModuleHomotopyCategory A) (1 : ℤ)).map ((toModuleHomotopy A).map u) =
      (toModuleHomotopy A).map (moduleConeHomotopyMap f₀ f₁ u v s hs) ≫
        ((toModuleHomotopy A).map (moduleConeProj f₁) ≫
          ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app M₁)
    rw [Category.assoc, ← Functor.commShiftIso_hom_naturality]
    change (toModuleHomotopy A).map (moduleConeProj f₀) ≫
      ((toModuleHomotopy A).map ((moduleShiftFunctor (A := A) 1).map u) ≫
        ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app M₁) = _
    rw [← Category.assoc, ← Functor.map_comp, ← moduleConeHomotopyMap_proj,
      Functor.map_comp, Category.assoc]

theorem homotopyStandardTriangle_complete_map (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (a : (toModuleHomotopy A).obj M₀ ⟶ (toModuleHomotopy A).obj M₁)
    (b : (toModuleHomotopy A).obj N₀ ⟶ (toModuleHomotopy A).obj N₁)
    (w : (toModuleHomotopy A).map f₀ ≫ b = a ≫ (toModuleHomotopy A).map f₁) :
    ∃ c : (homotopyStandardTriangle f₀).obj₃ ⟶ (homotopyStandardTriangle f₁).obj₃,
      (homotopyStandardTriangle f₀).mor₂ ≫ c = b ≫ (homotopyStandardTriangle f₁).mor₂ ∧
        (homotopyStandardTriangle f₀).mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ (homotopyStandardTriangle f₁).mor₃ := by
  obtain ⟨u, rfl⟩ := (toModuleHomotopy A).map_surjective a
  obtain ⟨v, rfl⟩ := (toModuleHomotopy A).map_surjective b
  rw [← Functor.map_comp, ← Functor.map_comp] at w
  obtain ⟨s, hs⟩ := (toModuleHomotopy_map_eq_iff A _ _).1 w
  let γ := homotopyStandardTriangleHomotopyMap f₀ f₁ u v s hs
  exact ⟨γ.hom₃, γ.comm₂, γ.comm₃⟩

end DGAlgebra
