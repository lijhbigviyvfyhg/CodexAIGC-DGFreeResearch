import MaoLuDGSupport.ModuleLimits

universe u v
open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [Mon_Class A]

def modClassOfMono (M : Mod_ C A) {Y : C} (ι : Y ⟶ M.X) [Mono ι]
    (action : A ⊗ Y ⟶ Y) (hact : action ≫ ι = A ◁ ι ≫ γ[A,M.X]) : Mod_Class A Y where
  smul := action
  one_smul' := by
    change η[A] ▷ Y ≫ action = (λ_ Y).hom
    apply (cancel_mono ι).1
    have hunit : η[A] ▷ M.X ≫ γ[A,M.X] = (λ_ M.X).hom := Mod_Class.one_smul (M := A) M.X
    rw [Category.assoc, hact, ← whisker_exchange_assoc]
    change (𝟙_ C) ◁ ι ≫ (η[A] ▷ M.X ≫ γ[A,M.X]) = _
    rw [hunit, leftUnitor_naturality]
  mul_smul' := by
    change μ[A] ▷ Y ≫ action = (α_ A A Y).hom ≫ A ◁ action ≫ action
    apply (cancel_mono ι).1
    have hmul : μ[A] ▷ M.X ≫ γ[A,M.X] =
        (α_ A A M.X).hom ≫ A ◁ γ[A,M.X] ≫ γ[A,M.X] := Mod_Class.mul_smul (M := A) M.X
    simp only [Category.assoc, hact]
    rw [← whisker_exchange_assoc]
    change (A ⊗ A) ◁ ι ≫ (μ[A] ▷ M.X ≫ γ[A,M.X]) = _
    rw [hmul]
    have hα : (A ⊗ A) ◁ ι ≫ (α_ A A M.X).hom = (α_ A A Y).hom ≫ A ◁ A ◁ ι :=
      associator_naturality_right A A ι
    calc
      _ = (α_ A A Y).hom ≫ A ◁ A ◁ ι ≫ A ◁ γ[A,M.X] ≫ γ[A,M.X] := by
        simpa only [Category.assoc] using
          congrArg (fun f => f ≫ A ◁ γ[A,M.X] ≫ γ[A,M.X]) hα
      _ = _ := by
        have hι : A ◁ action ≫ A ◁ ι = A ◁ (A ◁ ι ≫ γ[A,M.X]) := by
          rw [← whiskerLeft_comp, hact]
        simpa only [whiskerLeft_comp, Category.assoc] using
          congrArg (fun f => (α_ A A Y).hom ≫ f ≫ γ[A,M.X]) hι.symm

def moduleOfMono (M : Mod_ C A) {Y : C} (ι : Y ⟶ M.X) [Mono ι]
    (action : A ⊗ Y ⟶ Y) (hact : action ≫ ι = A ◁ ι ≫ γ[A,M.X]) : Mod_ C A where
  X := Y
  mod := modClassOfMono M ι action hact

def moduleOfMonoInclusion (M : Mod_ C A) {Y : C} (ι : Y ⟶ M.X) [Mono ι]
    (action : A ⊗ Y ⟶ Y) (hact : action ≫ ι = A ◁ ι ≫ γ[A,M.X]) :
    moduleOfMono M ι action hact ⟶ M :=
  Mod_.Hom.mk' ι hact

end DGAlgebra.InternalModule
