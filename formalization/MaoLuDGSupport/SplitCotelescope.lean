import DGAlgebra.SplitTelescope
import Mathlib.CategoryTheory.Limits.Opposites

universe u v
open CategoryTheory Limits Opposite
noncomputable section
namespace DGAlgebra
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {P : ℕ → C} {V : C}

def splitCotelescopeSplitting
    (a : ∀ n, P (n + 1) ⟶ P n) (b : ∀ n, V ⟶ P n) (s : ∀ n, P (n + 1) ⟶ V)
    (h₁ : ∀ n, s n ≫ b n = a n) (h₂ : ∀ n, b (n + 1) ≫ s n = 𝟙 V)
    (c : Fan P) (hc : IsLimit c) (d : c.pt ⟶ c.pt)
    (hd : ∀ n, d ≫ c.proj n = c.proj n - c.proj (n + 1) ≫ a n)
    (p : V ⟶ c.pt) (hp : ∀ n, p ≫ c.proj n = b n) (hz : p ≫ d = 0) :
    (ShortComplex.mk p d hz).Splitting := by
  have h₁' (n : ℕ) : (b n).op ≫ (s n).op = (a n).op := by
    rw [← op_comp, h₁]
  have h₂' (n : ℕ) : (s n).op ≫ (b (n + 1)).op = 𝟙 (op V) := by
    rw [← op_comp, h₂, op_id]
  have hd' (n : ℕ) : c.op.inj n ≫ d.op = c.op.inj n - (a n).op ≫ c.op.inj (n + 1) := by
    apply Quiver.Hom.unop_inj
    simpa only [Fan.op, cofan_mk_inj, unop_comp, sub_eq_add_neg, unop_add, unop_neg,
      Quiver.Hom.unop_op] using hd n
  have hp' (n : ℕ) : c.op.inj n ≫ p.op = (b n).op := by
    apply Quiver.Hom.unop_inj
    simpa only [Fan.op, cofan_mk_inj, unop_comp, Quiver.Hom.unop_op] using hp n
  exact (splitTelescopeSplitting (fun n => (a n).op) (fun n => (b n).op)
    (fun n => (s n).op) h₁' h₂' c.op (Fan.IsLimit.op hc) d.op hd' p.op hp').unop

end DGAlgebra
