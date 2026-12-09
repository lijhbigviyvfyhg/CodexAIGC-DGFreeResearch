import MaoLuDGSupport.MonoidalFunctorModuleFull
import DGAlgebra.ModuleTransport

open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.Full] [F.Faithful] (A : Mon_ C)
open Functor.LaxMonoidal

def reflectedMonoidalAction (X : C) (ρ : Mod_Class (F.mapMon.obj A).X (F.obj X)) :
    A.X ⊗ X ⟶ X :=
  F.preimage ((Functor.Monoidal.μIso F A.X X).inv ≫ ρ.smul)

omit [F.Faithful] in
theorem reflectedMonoidalAction_image (X : C) (ρ : Mod_Class (F.mapMon.obj A).X (F.obj X)) :
    Functor.LaxMonoidal.μ F A.X X ≫ F.map (reflectedMonoidalAction F A X ρ) = ρ.smul := by
  change (Functor.Monoidal.μIso F A.X X).hom ≫
    F.map (F.preimage ((Functor.Monoidal.μIso F A.X X).inv ≫ ρ.smul)) = _
  rw [F.map_preimage, Iso.hom_inv_id_assoc]

def reflectedMonoidalStructure (X : C) (ρ : Mod_Class (F.mapMon.obj A).X (F.obj X)) :
    Mod_Class A.X X where
  smul := reflectedMonoidalAction F A X ρ
  one_smul' := by
    letI := ρ
    apply F.map_injective
    apply (cancel_epi ((Functor.LaxMonoidal.ε F ▷ F.obj X) ≫
      Functor.LaxMonoidal.μ F (𝟙_ C) X)).1
    have ht : (Functor.LaxMonoidal.ε F ≫ F.map η[A.X]) ▷ F.obj X ≫
        (Functor.LaxMonoidal.μ F A.X X ≫ F.map (reflectedMonoidalAction F A X ρ)) =
        (λ_ (F.obj X)).hom := by
      rw [reflectedMonoidalAction_image]
      exact Mod_Class.one_smul (M := (F.mapMon.obj A).X) (F.obj X)
    simp only [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp] at ht
    rw [Functor.LaxMonoidal.left_unitality F X] at ht
    simpa only [Category.assoc] using ht
  mul_smul' := by
    letI := ρ
    apply F.map_injective
    apply (cancel_epi ((Functor.LaxMonoidal.μ F A.X A.X ▷ F.obj X) ≫
      Functor.LaxMonoidal.μ F (A.X ⊗ A.X) X)).1
    have ht : (Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X]) ▷ F.obj X ≫
        (Functor.LaxMonoidal.μ F A.X X ≫ F.map (reflectedMonoidalAction F A X ρ)) =
      (α_ (F.obj A.X) (F.obj A.X) (F.obj X)).hom ≫
        F.obj A.X ◁ (Functor.LaxMonoidal.μ F A.X X ≫ F.map (reflectedMonoidalAction F A X ρ)) ≫
          (Functor.LaxMonoidal.μ F A.X X ≫ F.map (reflectedMonoidalAction F A X ρ)) := by
      simp only [reflectedMonoidalAction_image]
      exact Mod_Class.mul_smul (M := (F.mapMon.obj A).X) (F.obj X)
    simp_rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
      whiskerLeft_comp, Category.assoc, μ_natural_right_assoc] at ht
    rw [← Functor.LaxMonoidal.associativity_assoc] at ht
    simpa only [Category.assoc, ← F.map_comp] using ht

def reflectMonoidalObj (X : C) (ρ : Mod_Class (F.mapMon.obj A).X (F.obj X)) : Mod_ C A.X where
  X := X
  mod := reflectedMonoidalStructure F A X ρ

def reflectMonoidalObjImageIso (X : C) (ρ : Mod_Class (F.mapMon.obj A).X (F.obj X)) :
    (mapMonoidal F A).obj (reflectMonoidalObj F A X ρ) ≅
      ({ X := F.obj X, mod := ρ } : Mod_ D (F.mapMon.obj A).X) := by
  apply eqToIso
  have hρ : ((mapMonoidal F A).obj (reflectMonoidalObj F A X ρ)).mod = ρ :=
    Mod_Class.ext _ _ (reflectedMonoidalAction_image F A X ρ)
  exact congrArg
    (fun σ : Mod_Class (F.mapMon.obj A).X (F.obj X) =>
      ({ X := F.obj X, mod := σ } : Mod_ D (F.mapMon.obj A).X)) hρ

instance mapMonoidal_essSurj [F.EssSurj] : (mapMonoidal F A).EssSurj where
  mem_essImage N := by
    let X := F.objPreimage N.X
    let e : F.obj X ≅ N.X := F.objObjPreimageIso N.X
    let N' := transport N e.symm
    refine ⟨reflectMonoidalObj F A X N'.mod, ⟨?_⟩⟩
    exact reflectMonoidalObjImageIso F A X N'.mod ≪≫ (transportIso N e.symm).symm

instance mapMonoidal_isEquivalence [F.IsEquivalence] : (mapMonoidal F A).IsEquivalence where

def mapMonoidalEquivalence [F.IsEquivalence] : Mod_ C A.X ≌ Mod_ D (F.mapMon.obj A).X :=
  (mapMonoidal F A).asEquivalence

end DGAlgebra.InternalModule
