import Mathlib.CategoryTheory.Monoidal.Mod_

open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] (A : Mon_ C)
open Functor.LaxMonoidal

def mapMonoidalObj (M : Mod_ C A.X) : Mod_ D (F.mapMon.obj A).X where
  X := F.obj M.X
  mod := {
    smul := Functor.LaxMonoidal.μ F A.X M.X ≫ F.map γ[A.X,M.X]
    one_smul' := by
      change (Functor.LaxMonoidal.ε F ≫ F.map η[A.X]) ▷ F.obj M.X ≫
        (Functor.LaxMonoidal.μ F A.X M.X ≫ F.map γ[A.X,M.X]) = (λ_ (F.obj M.X)).hom
      have hunit : η[A.X] ▷ M.X ≫ γ[A.X,M.X] = (λ_ M.X).hom :=
        Mod_Class.one_smul (M := A.X) M.X
      rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp, hunit]
      exact (Functor.LaxMonoidal.left_unitality F M.X).symm
    mul_smul' := by
      change (Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X]) ▷ F.obj M.X ≫
          (Functor.LaxMonoidal.μ F A.X M.X ≫ F.map γ[A.X,M.X]) =
        (α_ (F.obj A.X) (F.obj A.X) (F.obj M.X)).hom ≫
          F.obj A.X ◁ (Functor.LaxMonoidal.μ F A.X M.X ≫ F.map γ[A.X,M.X]) ≫
            (Functor.LaxMonoidal.μ F A.X M.X ≫ F.map γ[A.X,M.X])
      simp_rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
        whiskerLeft_comp, Category.assoc, μ_natural_right_assoc]
      have hmul : μ[A.X] ▷ M.X ≫ γ[A.X,M.X] =
          (α_ A.X A.X M.X).hom ≫ A.X ◁ γ[A.X,M.X] ≫ γ[A.X,M.X] :=
        Mod_Class.mul_smul (M := A.X) M.X
      slice_lhs 3 4 => rw [← F.map_comp, hmul]
      simp only [F.map_comp, Functor.LaxMonoidal.associativity_assoc] }

def mapMonoidal : Mod_ C A.X ⥤ Mod_ D (F.mapMon.obj A).X where
  obj := mapMonoidalObj F A
  map {M N} f := by
    letI : Mod_Class (F.mapMon.obj A).X (F.obj M.X) := (mapMonoidalObj F A M).mod
    letI : Mod_Class (F.mapMon.obj A).X (F.obj N.X) := (mapMonoidalObj F A N).mod
    refine Mod_.Hom.mk'' (F.map f.hom) ?_
    change (Functor.LaxMonoidal.μ F A.X M.X ≫ F.map γ[A.X,M.X]) ≫ F.map f.hom =
      (F.obj A.X ◁ F.map f.hom) ≫ Functor.LaxMonoidal.μ F A.X N.X ≫ F.map γ[A.X,N.X]
    rw [Category.assoc, μ_natural_right_assoc, ← F.map_comp, ← F.map_comp]
    have hf : γ[A.X,M.X] ≫ f.hom = A.X ◁ f.hom ≫ γ[A.X,N.X] :=
      IsMod_Hom.smul_hom (A := A.X) (f := f.hom)
    rw [hf]
  map_id M := Mod_.hom_ext _ _ (F.map_id M.X)
  map_comp f g := Mod_.hom_ext _ _ (F.map_comp f.hom g.hom)

end DGAlgebra.InternalModule
