import DGAlgebra.ModuleConeDesc
import DGAlgebra.ModuleBiprod

/-! Cylinders of DG modules, used to factor A-linear homotopies. -/

universe u v w

open CategoryTheory MonoidalCategory Limits HomologicalComplex
open CochainComplex CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleCylinderDiagonal (M : LeftModule A) : M ⟶ moduleBiprod M M := by
  letI : Mod_Class A.X (M.X ⊞ M.X) := (moduleBiprod M M).mod
  have h := IsMod_Hom.smul_hom (A := A.X) (f := (moduleBiprodLift (𝟙 M) (-𝟙 M)).hom)
  rw [moduleBiprodLift_hom, leftModule_neg_hom] at h
  exact Mod_.Hom.mk' (biprod.lift (𝟙 M.X) (-𝟙 M.X)) h

def moduleCylinderCodiagonal (M : LeftModule A) : moduleBiprod M M ⟶ M := by
  letI : Mod_Class A.X (M.X ⊞ M.X) := (moduleBiprod M M).mod
  have h := IsMod_Hom.smul_hom (A := A.X) (f := (moduleBiprodDesc (𝟙 M) (𝟙 M)).hom)
  rw [moduleBiprodDesc_hom] at h
  exact Mod_.Hom.mk' (biprod.desc (𝟙 M.X) (𝟙 M.X)) h

def moduleCylinder (M : LeftModule A) : LeftModule A := moduleCone (moduleCylinderDiagonal M)

def moduleCylinderι₀ (M : LeftModule A) : M ⟶ moduleCylinder M :=
  moduleBiprodInl M M ≫ moduleConeInr (moduleCylinderDiagonal M)

def moduleCylinderι₁ (M : LeftModule A) : M ⟶ moduleCylinder M :=
  moduleBiprodInr M M ≫ moduleConeInr (moduleCylinderDiagonal M)

@[simp]
theorem moduleCylinderDiagonal_comp_codiagonal (M : LeftModule A) :
    moduleCylinderDiagonal M ≫ moduleCylinderCodiagonal M = 0 := by
  apply Mod_.hom_ext
  change biprod.lift (𝟙 M.X) (-𝟙 M.X) ≫ biprod.desc (𝟙 M.X) (𝟙 M.X) = 0
  simp

def moduleCylinderπ (M : LeftModule A) : moduleCylinder M ⟶ M :=
  moduleConeDesc (moduleCylinderDiagonal M) 0 (moduleCylinderCodiagonal M) (by
    rw [moduleCylinderDiagonal_comp_codiagonal]
    simp)

@[simp]
theorem moduleCylinderι₀_π (M : LeftModule A) : moduleCylinderι₀ M ≫ moduleCylinderπ M = 𝟙 M := by
  change (moduleBiprodInl M M ≫ moduleConeInr (moduleCylinderDiagonal M)) ≫
    moduleConeDesc _ 0 _ _ = _
  rw [Category.assoc, moduleConeInr_desc]
  apply Mod_.hom_ext
  change biprod.inl ≫ biprod.desc (𝟙 M.X) (𝟙 M.X) = 𝟙 M.X
  simp

@[simp]
theorem moduleCylinderι₁_π (M : LeftModule A) : moduleCylinderι₁ M ≫ moduleCylinderπ M = 𝟙 M := by
  change (moduleBiprodInr M M ≫ moduleConeInr (moduleCylinderDiagonal M)) ≫
    moduleConeDesc _ 0 _ _ = _
  rw [Category.assoc, moduleConeInr_desc]
  apply Mod_.hom_ext
  change biprod.inr ≫ biprod.desc (𝟙 M.X) (𝟙 M.X) = 𝟙 M.X
  simp

theorem moduleCylinderπ_hom (M : LeftModule A) :
    (moduleCylinderπ M).hom = HomologicalComplex.cylinder.π M.X := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply homotopyCofiber.ext_from_X (moduleCylinderDiagonal M).hom (p + 1) p rfl
  · have hv := Cochain.congr_v
      (moduleConeInl_desc (moduleCylinderDiagonal M) 0 (moduleCylinderCodiagonal M)
        (by rw [moduleCylinderDiagonal_comp_codiagonal]; simp)) (p + 1) p (by omega)
    simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v] at hv
    change homotopyCofiber.inlX (moduleCylinderDiagonal M).hom (p + 1) p rfl ≫
      (moduleCylinderπ M).hom.f p = 0 at hv
    rw [hv]
    exact (HomologicalComplex.cylinder.inlX_π M.X (p + 1) p rfl).symm
  · have hv := congrArg (fun f : moduleBiprod M M ⟶ M => f.hom.f p)
      (moduleConeInr_desc (moduleCylinderDiagonal M) 0 (moduleCylinderCodiagonal M)
        (by rw [moduleCylinderDiagonal_comp_codiagonal]; simp))
    change homotopyCofiber.inrX (moduleCylinderDiagonal M).hom p ≫
      (moduleCylinderπ M).hom.f p = (biprod.desc (𝟙 M.X) (𝟙 M.X)).f p at hv
    rw [hv]
    exact (HomologicalComplex.cylinder.inrX_π M.X p).symm

theorem moduleCylinderπ_quasiIso (M : LeftModule A) : IsQuasiIso (moduleCylinderπ M) := by
  change QuasiIso (moduleCylinderπ M).hom
  rw [moduleCylinderπ_hom]
  let e := HomologicalComplex.cylinder.homotopyEquiv M.X
    (fun j => ⟨j - 1, by change j - 1 + 1 = j; omega⟩)
  exact quasiIso_of_homotopy_inverse e.hom e.inv e.homotopyHomInvId e.homotopyInvHomId

theorem moduleCylinderDiagonal_desc {M N : LeftModule A} (f g : M ⟶ N) :
    moduleCylinderDiagonal M ≫ moduleBiprodDesc f g = f - g := by
  apply Mod_.hom_ext
  rw [Mod_.comp_hom', moduleBiprodDesc_hom, leftModule_sub_hom]
  change biprod.lift (𝟙 M.X) (-𝟙 M.X) ≫ biprod.desc f.hom g.hom = f.hom - g.hom
  simp [sub_eq_add_neg]

def moduleCylinderDesc {M N : LeftModule A} (f g : M ⟶ N) (s : aLinearCochains M N (-1))
    (hs : δ (-1) 0 s.val = Cochain.ofHom f.hom - Cochain.ofHom g.hom) : moduleCylinder M ⟶ N :=
  moduleConeDesc (moduleCylinderDiagonal M) s (moduleBiprodDesc f g) (by
    rw [moduleCylinderDiagonal_desc, leftModule_sub_hom, Cochain.ofHom_sub]
    exact hs)

@[simp]
theorem moduleCylinderι₀_desc {M N : LeftModule A} (f g : M ⟶ N) (s : aLinearCochains M N (-1))
    (hs : δ (-1) 0 s.val = Cochain.ofHom f.hom - Cochain.ofHom g.hom) :
    moduleCylinderι₀ M ≫ moduleCylinderDesc f g s hs = f := by
  change (moduleBiprodInl M M ≫ moduleConeInr (moduleCylinderDiagonal M)) ≫
    moduleConeDesc _ s _ _ = f
  rw [Category.assoc, moduleConeInr_desc, moduleBiprodInl_desc]

@[simp]
theorem moduleCylinderι₁_desc {M N : LeftModule A} (f g : M ⟶ N) (s : aLinearCochains M N (-1))
    (hs : δ (-1) 0 s.val = Cochain.ofHom f.hom - Cochain.ofHom g.hom) :
    moduleCylinderι₁ M ≫ moduleCylinderDesc f g s hs = g := by
  change (moduleBiprodInr M M ≫ moduleConeInr (moduleCylinderDiagonal M)) ≫
    moduleConeDesc _ s _ _ = g
  rw [Category.assoc, moduleConeInr_desc, moduleBiprodInr_desc]

theorem ModuleHomotopic.cylinder_desc {M N : LeftModule A} {f g : M ⟶ N}
    (h : ModuleHomotopic f g) :
    ∃ u : moduleCylinder M ⟶ N, moduleCylinderι₀ M ≫ u = f ∧ moduleCylinderι₁ M ≫ u = g := by
  obtain ⟨s, hs⟩ := h
  exact ⟨moduleCylinderDesc f g s hs, moduleCylinderι₀_desc f g s hs,
    moduleCylinderι₁_desc f g s hs⟩

theorem ModuleHomotopic.map_eq_of_inverts_cylinder {E : Type v} [Category.{w} E]
    (F : LeftModule A ⥤ E) (hF : ∀ M : LeftModule A, IsIso (F.map (moduleCylinderπ M)))
    {M N : LeftModule A} {f g : M ⟶ N} (h : ModuleHomotopic f g) : F.map f = F.map g := by
  letI := hF M
  have hι : F.map (moduleCylinderι₀ M) = F.map (moduleCylinderι₁ M) := by
    apply (cancel_mono (F.map (moduleCylinderπ M))).1
    rw [← Functor.map_comp, ← Functor.map_comp, moduleCylinderι₀_π, moduleCylinderι₁_π]
  obtain ⟨u, h₀, h₁⟩ := h.cylinder_desc
  rw [← h₀, ← h₁, Functor.map_comp, Functor.map_comp, hι]

end DGAlgebra
