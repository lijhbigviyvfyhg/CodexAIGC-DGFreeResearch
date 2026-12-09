import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Tactic.Abel

/-! Splitting the telescope sequence of a tower that kills its augmentation kernels. -/

universe u v
open CategoryTheory Limits
noncomputable section
namespace DGAlgebra
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {P : ℕ → C} {V : C}

def telescopeCorrection (c : Cofan P) (s : ∀ n, V ⟶ P (n + 1)) : ℕ → (V ⟶ c.pt)
  | 0 => 0
  | n + 1 => telescopeCorrection c s n - s n ≫ c.inj (n + 1)

def telescopeRetraction (c : Cofan P) (hc : IsColimit c) (b : ∀ n, P n ⟶ V)
    (s : ∀ n, V ⟶ P (n + 1)) : c.pt ⟶ c.pt :=
  hc.desc (Cofan.mk c.pt (fun n => c.inj n + b n ≫ telescopeCorrection c s n))

@[reassoc]
theorem telescopeRetraction_ι (c : Cofan P) (hc : IsColimit c) (b : ∀ n, P n ⟶ V)
    (s : ∀ n, V ⟶ P (n + 1)) (n : ℕ) :
    c.inj n ≫ telescopeRetraction c hc b s = c.inj n + b n ≫ telescopeCorrection c s n :=
  Cofan.IsColimit.inj_desc _ hc n

variable (a : ∀ n, P n ⟶ P (n + 1)) (b : ∀ n, P n ⟶ V) (s : ∀ n, V ⟶ P (n + 1))
  (h₁ : ∀ n, b n ≫ s n = a n) (h₂ : ∀ n, s n ≫ b (n + 1) = 𝟙 V)

omit [Preadditive C] in
include h₁ h₂ in
theorem telescope_augmentation_comp (n : ℕ) : a n ≫ b (n + 1) = b n := by
  rw [← h₁ n, Category.assoc, h₂, Category.comp_id]

omit [Preadditive C] in
include h₁ h₂ in
theorem telescope_section_comp (n : ℕ) : s n ≫ a (n + 1) = s (n + 1) := by
  rw [← h₁ (n + 1), ← Category.assoc, h₂, Category.id_comp]

variable (c : Cofan P) (hc : IsColimit c) (d : c.pt ⟶ c.pt)
  (hd : ∀ n, c.inj n ≫ d = c.inj n - a n ≫ c.inj (n + 1))

include h₁ h₂ hd in
theorem telescopeCorrection_comp_d (n : ℕ) :
    telescopeCorrection c s n ≫ d = s n ≫ c.inj (n + 1) - s 0 ≫ c.inj 1 := by
  induction n with
  | zero => simp [telescopeCorrection]
  | succ n ih =>
      rw [telescopeCorrection, Preadditive.sub_comp, ih, Category.assoc, hd]
      simp only [Preadditive.comp_sub]
      rw [← Category.assoc, telescope_section_comp a b s h₁ h₂]
      abel

include h₁ h₂ hd in
theorem telescope_d_retraction : d ≫ telescopeRetraction c hc b s = 𝟙 c.pt := by
  apply Cofan.IsColimit.hom_ext hc
  intro n
  rw [← Category.assoc, hd, Preadditive.sub_comp, telescopeRetraction_ι,
    Category.assoc, telescopeRetraction_ι]
  simp only [Preadditive.comp_add, Category.comp_id]
  rw [← Category.assoc, telescope_augmentation_comp a b s h₁ h₂, telescopeCorrection]
  simp only [Preadditive.comp_sub]
  rw [← Category.assoc, h₁]
  abel

variable (p : c.pt ⟶ V) (hp : ∀ n, c.inj n ≫ p = b n)

include h₁ h₂ hc hd hp in
theorem telescope_d_p : d ≫ p = 0 := by
  apply Cofan.IsColimit.hom_ext hc
  intro n
  rw [← Category.assoc, hd, Preadditive.sub_comp, Category.assoc, hp, hp,
    telescope_augmentation_comp a b s h₁ h₂, sub_self, comp_zero]

omit [Preadditive C] in
include h₂ hp in
theorem telescope_section_p : (s 0 ≫ c.inj 1) ≫ p = 𝟙 V := by
  rw [Category.assoc, hp, h₂]

include h₁ h₂ hd hp in
theorem telescope_middle_id :
    telescopeRetraction c hc b s ≫ d + p ≫ (s 0 ≫ c.inj 1) = 𝟙 c.pt := by
  apply Cofan.IsColimit.hom_ext hc
  intro n
  simp only [Preadditive.comp_add, Category.comp_id]
  rw [telescopeRetraction_ι_assoc, ← Category.assoc, hp]
  simp only [Preadditive.add_comp, Category.assoc]
  rw [hd, telescopeCorrection_comp_d a b s h₁ h₂ c d hd]
  simp only [Preadditive.comp_sub]
  rw [← Category.assoc, h₁]
  abel

def splitTelescopeShortComplex : ShortComplex C :=
  ShortComplex.mk d p (telescope_d_p a b s h₁ h₂ c hc d hd p hp)

def splitTelescopeSplitting : (splitTelescopeShortComplex a b s h₁ h₂ c hc d hd p hp).Splitting where
  r := telescopeRetraction c hc b s
  s := s 0 ≫ c.inj 1
  f_r := telescope_d_retraction a b s h₁ h₂ c hc d hd
  s_g := telescope_section_p b s h₂ c p hp
  id := telescope_middle_id a b s h₁ h₂ c hc d hd p hp

end DGAlgebra
