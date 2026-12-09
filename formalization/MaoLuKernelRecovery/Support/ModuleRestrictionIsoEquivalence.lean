import MaoLuKoszulEvaluation.Support.ModuleRestrictionDGFunctor
import MaoLuScalarSupport.ModuleRestrictionHomotopy

/-! Restriction through an algebra isomorphism, with its actual inverse and identity comparisons. -/

universe u
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

theorem restrictScalarsIso_roundtrip_action (e : A ≅ B) (M : LeftModule B) :
    actionMap ((restrictScalars e.inv).obj ((restrictScalars e.hom).obj M)) = actionMap M := by
  change e.inv.hom ▷ M.X ≫ (e.hom.hom ▷ M.X ≫ actionMap M) = actionMap M
  have h : e.inv.hom ≫ e.hom.hom = 𝟙 B.X := congrArg Mon_.Hom.hom e.inv_hom_id
  rw [← Category.assoc, ← comp_whiskerRight, h, id_whiskerRight, Category.id_comp]

def restrictScalarsIsoUnitComponent (e : A ≅ B) (M : LeftModule B) :
    M ≅ (restrictScalars e.inv).obj ((restrictScalars e.hom).obj M) where
  hom := Mod_.Hom.mk' (𝟙 M.X) (by
    change actionMap M ≫ 𝟙 M.X = B.X ◁ 𝟙 M.X ≫
      actionMap ((restrictScalars e.inv).obj ((restrictScalars e.hom).obj M))
    rw [restrictScalarsIso_roundtrip_action e M]
    calc
      _ = actionMap M := Category.comp_id (actionMap M)
      _ = _ := by simp only [whiskerLeft_id, Category.id_comp])
  inv := Mod_.Hom.mk' (𝟙 M.X) (by
    change actionMap ((restrictScalars e.inv).obj ((restrictScalars e.hom).obj M)) ≫ 𝟙 M.X =
      B.X ◁ 𝟙 M.X ≫ actionMap M
    rw [restrictScalarsIso_roundtrip_action e M]
    calc
      _ = actionMap M := Category.comp_id (actionMap M)
      _ = _ := by simp only [whiskerLeft_id, Category.id_comp])
  hom_inv_id := by apply Mod_.hom_ext; exact Category.id_comp _
  inv_hom_id := by apply Mod_.hom_ext; exact Category.id_comp _

def restrictScalarsIsoUnit (e : A ≅ B) :
    𝟭 (LeftModule B) ≅ restrictScalars e.hom ⋙ restrictScalars e.inv :=
  NatIso.ofComponents (restrictScalarsIsoUnitComponent e) (by
    intro M N f
    apply Mod_.hom_ext
    change f.hom ≫ 𝟙 N.X = 𝟙 M.X ≫ f.hom
    rw [Category.comp_id, Category.id_comp])

def restrictScalarsIsoCounit (e : A ≅ B) :
    restrictScalars e.inv ⋙ restrictScalars e.hom ≅ 𝟭 (LeftModule A) :=
  (restrictScalarsIsoUnit e.symm).symm

def restrictScalarsIsoEquivalence (e : A ≅ B) : LeftModule B ≌ LeftModule A where
  functor := restrictScalars e.hom
  inverse := restrictScalars e.inv
  unitIso := restrictScalarsIsoUnit e
  counitIso := restrictScalarsIsoCounit e
  functor_unitIso_comp M := by
    apply Mod_.hom_ext
    change 𝟙 M.X ≫ 𝟙 M.X = 𝟙 M.X
    exact Category.id_comp _

end DGAlgebra
