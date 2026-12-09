import DGAlgebra.ModuleFreeHom

/-! Extending homogeneous base-ring maps to free DG modules. -/

universe u
open CategoryTheory HomologicalComplex MonoidalCategory
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

def freeModuleCounit (M : LeftModule A) : freeModule A M.X ⟶ M :=
  InternalModule.freeLift A.X (𝟙 M.X)

theorem freeModuleCounit_hom (M : LeftModule A) :
    (freeModuleCounit A M).hom = actionMap M := by
  change A.X ◁ 𝟙 M.X ≫ actionMap M = actionMap M
  simp

def freeModuleLiftCochain {K : Complex.{u,u} R} {M : LeftModule A} {n : ℤ}
    (f : Cochain K M.X n) : aLinearCochains (freeModule A K) M n :=
  moduleCochainComp (freeModuleCochain A f)
    ⟨Cochain.ofHom (freeModuleCounit A M).hom, isALinear_strictMap _⟩ (add_zero n)

theorem freeModuleLiftCochain_δ {K : Complex.{u,u} R} {M : LeftModule A} {n : ℤ}
    (f : Cochain K M.X n) :
    δ n (n + 1) (freeModuleLiftCochain A f).val =
      (freeModuleLiftCochain A (δ n (n + 1) f)).val := by
  change δ n (n + 1) ((tensorLeftCochain A.X f).comp
    (Cochain.ofHom (freeModuleCounit A M).hom) (add_zero n)) =
    (tensorLeftCochain A.X (δ n (n + 1) f)).comp
      (Cochain.ofHom (freeModuleCounit A M).hom) (add_zero (n + 1))
  rw [δ_comp_ofHom, tensorLeftCochain_δ]

theorem freeModuleLiftCochain_ofHom {K : Complex.{u,u} R} {M : LeftModule A} (f : K ⟶ M.X) :
    (freeModuleLiftCochain A (Cochain.ofHom f)).val =
      Cochain.ofHom (InternalModule.freeLift A.X f).hom := by
  change (tensorLeftCochain A.X (Cochain.ofHom f)).comp
    (Cochain.ofHom (freeModuleCounit A M).hom) (add_zero 0) = _
  rw [tensorLeftCochain_ofHom, ← Cochain.ofHom_comp]
  apply congrArg Cochain.ofHom
  change A.X ◁ f ≫ (freeModuleCounit A M).hom = A.X ◁ f ≫ actionMap M
  rw [freeModuleCounit_hom]

theorem freeModuleLift_comp {K : Complex.{u,u} R} {M N : LeftModule A}
    (f : K ⟶ M.X) (g : M ⟶ N) :
    InternalModule.freeLift A.X (f ≫ g.hom) = InternalModule.freeLift A.X f ≫ g := by
  apply Mod_.hom_ext
  change A.X ◁ (f ≫ g.hom) ≫ actionMap N = (A.X ◁ f ≫ actionMap M) ≫ g.hom
  have hg : actionMap M ≫ g.hom = A.X ◁ g.hom ≫ actionMap N :=
    IsMod_Hom.smul_hom (A := A.X) (f := g.hom)
  rw [whiskerLeft_comp, Category.assoc, Category.assoc, hg]

theorem freeModuleLiftCochain_boundary {K : Complex.{u,u} R} {M : LeftModule A}
    (t : Cochain K M.X (-1)) (f : K ⟶ M.X) (ht : δ (-1) 0 t = Cochain.ofHom f) :
    δ (-1) 0 (freeModuleLiftCochain A t).val =
      Cochain.ofHom (InternalModule.freeLift A.X f).hom := by
  have hδ : δ (-1) 0 (freeModuleLiftCochain A t).val =
      (freeModuleLiftCochain A (δ (-1) 0 t)).val := by
    simpa using freeModuleLiftCochain_δ A t
  rw [hδ, ht, freeModuleLiftCochain_ofHom]

end DGAlgebra
