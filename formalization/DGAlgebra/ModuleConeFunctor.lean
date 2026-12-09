import DGAlgebra.ModuleConeDesc
import DGAlgebra.ModuleStandardTriangle

/-! A commutative square of strict DG maps induces a map of standard cone triangles. -/

universe u

open CategoryTheory HomologicalComplex
open CategoryTheory.Pretriangulated
open CochainComplex CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}
  {M₀ N₀ M₁ N₁ : LeftModule A}

theorem moduleConeMap_condition (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (u : M₀ ⟶ M₁) (v : N₀ ⟶ N₁) (w : f₀ ≫ v = u ≫ f₁) :
    δ (-1) 0 ((Cochain.ofHom u.hom).comp (moduleConeInlCochain f₁).val (zero_add (-1))) =
      Cochain.ofHom (f₀ ≫ (v ≫ moduleConeInr f₁)).hom := by
  change δ (-1) 0 ((Cochain.ofHom u.hom).comp (mappingCone.inl f₁.hom) (zero_add (-1))) = _
  rw [δ_ofHom_comp, mappingCone.δ_inl, ← Cochain.ofHom_comp]
  have hw : u ≫ (f₁ ≫ moduleConeInr f₁) = f₀ ≫ (v ≫ moduleConeInr f₁) := by
    rw [← Category.assoc, ← w, Category.assoc]
  exact congrArg (fun k : M₀ ⟶ moduleCone f₁ => Cochain.ofHom k.hom) hw

def moduleConeMap (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (u : M₀ ⟶ M₁) (v : N₀ ⟶ N₁) (w : f₀ ≫ v = u ≫ f₁) : moduleCone f₀ ⟶ moduleCone f₁ :=
  moduleConeDesc f₀
    (moduleCochainComp ⟨Cochain.ofHom u.hom, isALinear_strictMap u⟩
      (moduleConeInlCochain f₁) (zero_add (-1)))
    (v ≫ moduleConeInr f₁) (moduleConeMap_condition f₀ f₁ u v w)

@[simp]
theorem moduleConeMap_inr (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (u : M₀ ⟶ M₁) (v : N₀ ⟶ N₁) (w : f₀ ≫ v = u ≫ f₁) :
    moduleConeInr f₀ ≫ moduleConeMap f₀ f₁ u v w = v ≫ moduleConeInr f₁ :=
  moduleConeInr_desc _ _ _ _

theorem moduleConeMap_inl (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (u : M₀ ⟶ M₁) (v : N₀ ⟶ N₁) (w : f₀ ≫ v = u ≫ f₁) :
    (moduleConeInlCochain f₀).val.comp (Cochain.ofHom (moduleConeMap f₀ f₁ u v w).hom)
        (add_zero (-1)) =
      (Cochain.ofHom u.hom).comp (moduleConeInlCochain f₁).val (zero_add (-1)) :=
  moduleConeInl_desc _ _ _ _

theorem moduleConeMap_proj (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (u : M₀ ⟶ M₁) (v : N₀ ⟶ N₁) (w : f₀ ≫ v = u ≫ f₁) :
    moduleConeMap f₀ f₁ u v w ≫ moduleConeProj f₁ =
      moduleConeProj f₀ ≫ (moduleShiftFunctor (A := A) 1).map u := by
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext p
  simp only [Mod_.comp_hom', HomologicalComplex.comp_f, moduleShiftFunctor_map_hom]
  change (moduleConeMap f₀ f₁ u v w).hom.f p ≫ homotopyCofiber.fstX f₁.hom p (p + 1) rfl =
    homotopyCofiber.fstX f₀.hom p (p + 1) rfl ≫ u.hom.f (p + 1)
  apply homotopyCofiber.ext_from_X f₀.hom (p + 1) p rfl
  · have hv := Cochain.congr_v (moduleConeMap_inl f₀ f₁ u v w) (p + 1) p (by omega)
    simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v] at hv
    change homotopyCofiber.inlX f₀.hom (p + 1) p rfl ≫ (moduleConeMap f₀ f₁ u v w).hom.f p =
      u.hom.f (p + 1) ≫ homotopyCofiber.inlX f₁.hom (p + 1) p rfl at hv
    rw [← Category.assoc, hv, Category.assoc, homotopyCofiber.inlX_fstX,
      Category.comp_id, ← Category.assoc, homotopyCofiber.inlX_fstX, Category.id_comp]
  · have hv := congrArg (fun k : N₀ ⟶ moduleCone f₁ => k.hom.f p)
      (moduleConeMap_inr f₀ f₁ u v w)
    change homotopyCofiber.inrX f₀.hom p ≫ (moduleConeMap f₀ f₁ u v w).hom.f p =
      v.hom.f p ≫ homotopyCofiber.inrX f₁.hom p at hv
    rw [← Category.assoc, hv, Category.assoc, homotopyCofiber.inrX_fstX,
      ← Category.assoc, homotopyCofiber.inrX_fstX]
    simp

def moduleStandardTriangleMap (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (u : M₀ ⟶ M₁) (v : N₀ ⟶ N₁) (w : f₀ ≫ v = u ≫ f₁) :
    moduleStandardTriangle f₀ ⟶ moduleStandardTriangle f₁ where
  hom₁ := u
  hom₂ := v
  hom₃ := moduleConeMap f₀ f₁ u v w
  comm₁ := w
  comm₂ := moduleConeMap_inr f₀ f₁ u v w
  comm₃ := (moduleConeMap_proj f₀ f₁ u v w).symm

end DGAlgebra
