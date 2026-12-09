import MaoLuDGSupport.ModuleInjectiveModels
import Mathlib.CategoryTheory.Adjunction.Basic

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

def injectiveDerivedSection : HomotopyDerived A ⥤ ModuleHomotopyCategory A :=
  (kInjectiveDerivedEquivalenceAll A).inverse ⋙ (homotopyKInjective A).ι

def injectiveDerivedSectionCounitIso :
    injectiveDerivedSection A ⋙ homotopyToDerived A ≅ 𝟭 (HomotopyDerived A) :=
  Functor.associator (kInjectiveDerivedEquivalenceAll A).inverse
    (homotopyKInjective A).ι (homotopyToDerived A) ≪≫ (kInjectiveDerivedEquivalenceAll A).counitIso

theorem injectiveDerivedSection_injective (X : HomotopyDerived A) :
    homotopyKInjective A ((injectiveDerivedSection A).obj X) :=
  ((kInjectiveDerivedEquivalenceAll A).inverse.obj X).property

def injectiveDerivedSectionHomEquiv (M : ModuleHomotopyCategory A) (X : HomotopyDerived A) :
    ((homotopyToDerived A).obj M ⟶ X) ≃ (M ⟶ (injectiveDerivedSection A).obj X) :=
  ((homotopyKInjectiveDerivedHomEquiv A (injectiveDerivedSection_injective A X)).trans
    (Linear.homCongr R (Iso.refl ((homotopyToDerived A).obj M))
      ((injectiveDerivedSectionCounitIso A).app X))).symm.toEquiv

theorem injectiveDerivedSectionHomEquiv_symm_apply (M : ModuleHomotopyCategory A) (X : HomotopyDerived A)
    (f : M ⟶ (injectiveDerivedSection A).obj X) :
    (injectiveDerivedSectionHomEquiv A M X).symm f =
      (homotopyToDerived A).map f ≫ ((injectiveDerivedSectionCounitIso A).app X).hom := by
  change (𝟙 _ ≫ (homotopyToDerived A).map f) ≫ _ = _
  rw [Category.id_comp]

theorem injectiveDerivedSectionHomEquiv_left {M M' : ModuleHomotopyCategory A}
    (X : HomotopyDerived A) (u : M' ⟶ M) (f : M ⟶ (injectiveDerivedSection A).obj X) :
    (injectiveDerivedSectionHomEquiv A M' X).symm (u ≫ f) =
      (homotopyToDerived A).map u ≫ (injectiveDerivedSectionHomEquiv A M X).symm f := by
  rw [injectiveDerivedSectionHomEquiv_symm_apply, injectiveDerivedSectionHomEquiv_symm_apply,
    Functor.map_comp, Category.assoc]

theorem injectiveDerivedSectionHomEquiv_right (M : ModuleHomotopyCategory A)
    {X Y : HomotopyDerived A} (f : M ⟶ (injectiveDerivedSection A).obj X) (g : X ⟶ Y) :
    (injectiveDerivedSectionHomEquiv A M Y).symm (f ≫ (injectiveDerivedSection A).map g) =
      (injectiveDerivedSectionHomEquiv A M X).symm f ≫ g := by
  rw [injectiveDerivedSectionHomEquiv_symm_apply, injectiveDerivedSectionHomEquiv_symm_apply,
    Functor.map_comp, Category.assoc]
  have hnat := (injectiveDerivedSectionCounitIso A).hom.naturality g
  change (homotopyToDerived A).map ((injectiveDerivedSection A).map g) ≫
    ((injectiveDerivedSectionCounitIso A).app Y).hom =
      ((injectiveDerivedSectionCounitIso A).app X).hom ≫ g at hnat
  rw [hnat, Category.assoc]

def injectiveDerivedSectionAdjunction : homotopyToDerived A ⊣ injectiveDerivedSection A :=
  Adjunction.mkOfHomEquiv {
    homEquiv := injectiveDerivedSectionHomEquiv A
    homEquiv_naturality_left_symm := by
      intro M' M X u f
      exact injectiveDerivedSectionHomEquiv_left A X u f
    homEquiv_naturality_right := by
      intro M X Y f g
      apply (injectiveDerivedSectionHomEquiv A M Y).symm.injective
      rw [(injectiveDerivedSectionHomEquiv A M Y).symm_apply_apply,
        injectiveDerivedSectionHomEquiv_right,
        (injectiveDerivedSectionHomEquiv A M X).symm_apply_apply] }

end DGAlgebra
