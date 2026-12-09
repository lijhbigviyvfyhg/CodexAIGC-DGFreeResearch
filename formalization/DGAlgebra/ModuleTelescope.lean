import DGAlgebra.ModuleProjectiveCoproduct
import DGAlgebra.ModuleConeDesc

/-! The telescope cocone and its map to any compatible strict cocone. -/

universe u
open CategoryTheory HomologicalComplex MonoidalCategory Limits
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleSequenceDesc (P : ℕ → LeftModule A) {N : LeftModule A} (g : ∀ n, P n ⟶ N) :
    moduleSequenceSum P ⟶ N :=
  moduleCoproductDesc (fun n : ULift.{u} ℕ => P n.down) (fun n => g n.down)

@[simp, reassoc]
theorem moduleSequenceι_desc (P : ℕ → LeftModule A) {N : LeftModule A}
    (g : ∀ n, P n ⟶ N) (n : ℕ) : moduleSequenceι P n ≫ moduleSequenceDesc P g = g n :=
  moduleCoproductι_desc (fun n : ULift.{u} ℕ => P n.down) _ ⟨n⟩

theorem moduleSequenceShift_desc (P : ℕ → LeftModule A) (f : ∀ n, P n ⟶ P (n + 1))
    {N : LeftModule A} (g : ∀ n, P n ⟶ N) (hg : ∀ n, f n ≫ g (n + 1) = g n) :
    moduleSequenceShift P f ≫ moduleSequenceDesc P g = moduleSequenceDesc P g := by
  apply Cofan.IsColimit.hom_ext
    (moduleCoproductIsColimit (fun n : ULift.{u} ℕ => P n.down))
  intro n
  change moduleSequenceι P n.down ≫ (moduleSequenceShift P f ≫ moduleSequenceDesc P g) =
    moduleSequenceι P n.down ≫ moduleSequenceDesc P g
  rw [← Category.assoc, moduleSequenceShift_ι, Category.assoc, moduleSequenceι_desc,
    moduleSequenceι_desc, hg]

def moduleTelescopeι (P : ℕ → LeftModule A) (f : ∀ n, P n ⟶ P (n + 1)) (n : ℕ) :
    P n ⟶ moduleTelescope P f :=
  moduleSequenceι P n ≫ moduleConeInr (𝟙 (moduleSequenceSum P) - moduleSequenceShift P f)

def moduleTelescopeMap (P : ℕ → LeftModule A) (f : ∀ n, P n ⟶ P (n + 1))
    {N : LeftModule A} (g : ∀ n, P n ⟶ N) (hg : ∀ n, f n ≫ g (n + 1) = g n) :
    moduleTelescope P f ⟶ N :=
  moduleConeDesc (𝟙 (moduleSequenceSum P) - moduleSequenceShift P f) 0
    (moduleSequenceDesc P g) (by
      have h : (𝟙 (moduleSequenceSum P) - moduleSequenceShift P f) ≫
          moduleSequenceDesc P g = 0 := by
        rw [Preadditive.sub_comp, Category.id_comp, moduleSequenceShift_desc P f g hg, sub_self]
      change δ (-1) 0 (0 : Cochain (moduleSequenceSum P).X N.X (-1)) = _
      rw [δ_zero, h, leftModule_zero_hom, Cochain.ofHom_zero])

@[simp, reassoc]
theorem moduleTelescopeι_map (P : ℕ → LeftModule A) (f : ∀ n, P n ⟶ P (n + 1))
    {N : LeftModule A} (g : ∀ n, P n ⟶ N) (hg : ∀ n, f n ≫ g (n + 1) = g n) (n : ℕ) :
    moduleTelescopeι P f n ≫ moduleTelescopeMap P f g hg = g n := by
  change (moduleSequenceι P n ≫ moduleConeInr _) ≫ moduleConeDesc _ 0 (moduleSequenceDesc P g) _ = _
  rw [Category.assoc, moduleConeInr_desc, moduleSequenceι_desc]

theorem moduleHomotopic_sub_zero_iff {M N : LeftModule A} (f g : M ⟶ N) :
    ModuleHomotopic (f - g) 0 ↔ ModuleHomotopic f g := by
  simp only [ModuleHomotopic, leftModule_sub_hom, leftModule_zero_hom,
    Cochain.ofHom_sub, Cochain.ofHom_zero, sub_zero]

theorem moduleTelescopeι_homotopic (P : ℕ → LeftModule A) (f : ∀ n, P n ⟶ P (n + 1)) (n : ℕ) :
    ModuleHomotopic (moduleTelescopeι P f n) (f n ≫ moduleTelescopeι P f (n + 1)) := by
  have h := ModuleHomotopic.compLeft (moduleSequenceι P n)
    (moduleCone_comp_inr_nullHomotopic (𝟙 (moduleSequenceSum P) - moduleSequenceShift P f))
  have he : moduleSequenceι P n ≫
      ((𝟙 (moduleSequenceSum P) - moduleSequenceShift P f) ≫
        moduleConeInr (𝟙 (moduleSequenceSum P) - moduleSequenceShift P f)) =
      moduleTelescopeι P f n - f n ≫ moduleTelescopeι P f (n + 1) := by
    rw [← Category.assoc, Preadditive.comp_sub, Category.comp_id, moduleSequenceShift_ι,
      Preadditive.sub_comp, Category.assoc]
    rfl
  rw [he, comp_zero] at h
  exact (moduleHomotopic_sub_zero_iff _ _).1 h

end DGAlgebra
