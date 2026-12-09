import DGAlgebra.ModuleKProjectiveResolution
import DGAlgebra.ModuleKResolutionComparison
import Mathlib.CategoryTheory.Adjunction.Basic

/-! K-projective replacement is left adjoint to the derived localization. -/

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

def projectiveDerivedSection : HomotopyDerived A ⥤ ModuleHomotopyCategory A :=
  (kProjectiveDerivedEquivalence A (hasEnoughKProjectives A)).inverse ⋙ (homotopyKProjective A).ι

def projectiveDerivedSectionCounitIso :
    projectiveDerivedSection A ⋙ homotopyToDerived A ≅ 𝟭 (HomotopyDerived A) :=
  Functor.associator (kProjectiveDerivedEquivalence A (hasEnoughKProjectives A)).inverse
    (homotopyKProjective A).ι (homotopyToDerived A) ≪≫
      (kProjectiveDerivedEquivalence A (hasEnoughKProjectives A)).counitIso

theorem projectiveDerivedSection_projective (X : HomotopyDerived A) :
    homotopyKProjective A ((projectiveDerivedSection A).obj X) :=
  ((kProjectiveDerivedEquivalence A (hasEnoughKProjectives A)).inverse.obj X).property

def projectiveDerivedSectionHomEquiv (X : HomotopyDerived A) (M : ModuleHomotopyCategory A) :
    ((projectiveDerivedSection A).obj X ⟶ M) ≃ (X ⟶ (homotopyToDerived A).obj M) :=
  (homotopyKProjectiveDerivedHomEquiv A (projectiveDerivedSection_projective A X)).toEquiv.trans
    (Linear.homCongr R ((projectiveDerivedSectionCounitIso A).app X)
      (Iso.refl ((homotopyToDerived A).obj M))).toEquiv

theorem projectiveDerivedSectionHomEquiv_apply (X : HomotopyDerived A) (M : ModuleHomotopyCategory A)
    (f : (projectiveDerivedSection A).obj X ⟶ M) :
    projectiveDerivedSectionHomEquiv A X M f =
      ((projectiveDerivedSectionCounitIso A).app X).inv ≫ (homotopyToDerived A).map f := by
  change (_ ≫ (homotopyToDerived A).map f) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

theorem projectiveDerivedSectionHomEquiv_left {X X' : HomotopyDerived A}
    (M : ModuleHomotopyCategory A) (u : X' ⟶ X) (f : (projectiveDerivedSection A).obj X ⟶ M) :
    projectiveDerivedSectionHomEquiv A X' M ((projectiveDerivedSection A).map u ≫ f) =
      u ≫ projectiveDerivedSectionHomEquiv A X M f := by
  rw [projectiveDerivedSectionHomEquiv_apply, projectiveDerivedSectionHomEquiv_apply, Functor.map_comp]
  have hnat : ((projectiveDerivedSectionCounitIso A).app X').inv ≫
      (homotopyToDerived A).map ((projectiveDerivedSection A).map u) =
        u ≫ ((projectiveDerivedSectionCounitIso A).app X).inv :=
    ((projectiveDerivedSectionCounitIso A).inv.naturality u).symm
  rw [← Category.assoc, hnat, Category.assoc]

theorem projectiveDerivedSectionHomEquiv_right (X : HomotopyDerived A)
    {M N : ModuleHomotopyCategory A} (f : (projectiveDerivedSection A).obj X ⟶ M) (g : M ⟶ N) :
    projectiveDerivedSectionHomEquiv A X N (f ≫ g) =
      projectiveDerivedSectionHomEquiv A X M f ≫ (homotopyToDerived A).map g := by
  rw [projectiveDerivedSectionHomEquiv_apply, projectiveDerivedSectionHomEquiv_apply,
    Functor.map_comp, Category.assoc]

def projectiveDerivedSectionAdjunction : projectiveDerivedSection A ⊣ homotopyToDerived A :=
  Adjunction.mkOfHomEquiv {
    homEquiv := projectiveDerivedSectionHomEquiv A
    homEquiv_naturality_left_symm := by
      intro X' X M u f
      apply (projectiveDerivedSectionHomEquiv A X' M).injective
      rw [(projectiveDerivedSectionHomEquiv A X' M).apply_symm_apply,
        projectiveDerivedSectionHomEquiv_left,
        (projectiveDerivedSectionHomEquiv A X M).apply_symm_apply]
    homEquiv_naturality_right := by
      intro X M N f g
      exact projectiveDerivedSectionHomEquiv_right A X f g }

end DGAlgebra
