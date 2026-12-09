import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! A split extension by an additive vector group, with diagonal weights.
The matrix representations are constructed separately, rather than assumed. -/

namespace MaoLu41

@[ext]
structure Weighted (k : Type*) [Field k] (n : ℕ) (w : Fin n → ℕ) where
  a : kˣ
  x : Fin n → k

namespace Weighted

variable {k : Type*} [Field k] {n : ℕ} {w : Fin n → ℕ}

instance : Mul (Weighted k n w) where
  mul g h := ⟨g.a * h.a, fun i => g.x i + (↑g.a⁻¹ : k) ^ w i * h.x i⟩
instance : One (Weighted k n w) where
  one := ⟨1, fun _ => 0⟩
instance : Inv (Weighted k n w) where
  inv g := ⟨g.a⁻¹, fun i => -(↑g.a : k) ^ w i * g.x i⟩

@[simp] theorem mul_a (g h : Weighted k n w) : (g*h).a = g.a*h.a := rfl
@[simp] theorem mul_x (g h : Weighted k n w) (i : Fin n) :
    (g*h).x i = g.x i + (↑g.a⁻¹ : k)^w i * h.x i := rfl
@[simp] theorem one_a : (1 : Weighted k n w).a = 1 := rfl
@[simp] theorem one_x (i : Fin n) : (1 : Weighted k n w).x i = 0 := rfl
@[simp] theorem inv_a (g : Weighted k n w) : g⁻¹.a = g.a⁻¹ := rfl
@[simp] theorem inv_x (g : Weighted k n w) (i : Fin n) :
    g⁻¹.x i = -(↑g.a : k)^w i * g.x i := rfl

instance : Group (Weighted k n w) where
  mul_assoc g h l := by
    apply Weighted.ext
    · exact mul_assoc _ _ _
    · funext i
      simp only [mul_x, mul_a, mul_inv_rev, Units.val_mul, mul_pow]
      ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    apply Weighted.ext
    · simp
    · funext i; simp

def sigma : Weighted k n w →* kˣ where
  toFun := a
  map_one' := rfl
  map_mul' _ _ := rfl

def kernel : Subgroup (Weighted k n w) := (sigma).ker

instance : (kernel (k:=k) (w:=w)).Normal :=
  inferInstanceAs (sigma (k:=k) (w:=w)).ker.Normal

@[simp] theorem mem_kernel (g : Weighted k n w) : g ∈ kernel ↔ g.a = 1 := Iff.rfl

def u (v : Fin n → k) : Weighted k n w := ⟨1,v⟩
def diag (a : kˣ) : Weighted k n w := ⟨a,fun _ => 0⟩

@[simp] theorem u_a (v : Fin n → k) : (u v : Weighted k n w).a = 1 := rfl
@[simp] theorem u_x (v : Fin n → k) (i : Fin n) : (u v : Weighted k n w).x i = v i := rfl
@[simp] theorem diag_a (a : kˣ) : (diag a : Weighted k n w).a = a := rfl
@[simp] theorem diag_x (a : kˣ) (i : Fin n) : (diag a : Weighted k n w).x i = 0 := rfl

theorem sigma_surjective : Function.Surjective (sigma : Weighted k n w →* kˣ) :=
  fun a => ⟨diag a, rfl⟩

theorem eq_u_of_mem_kernel {g : Weighted k n w} (h : g ∈ kernel) : g = u g.x := by
  apply Weighted.ext
  · exact h
  · rfl

@[simp] theorem u_mul (v z : Fin n → k) : (u v : Weighted k n w) * u z = u (v+z) := by
  ext <;> simp

@[simp] theorem u_inv (v : Fin n → k) : (u v : Weighted k n w)⁻¹ = u (-v) := by
  ext <;> simp

theorem kernel_commute (g h : kernel (k:=k) (w:=w)) : g*h = h*g := by
  apply Subtype.ext
  have hg := eq_u_of_mem_kernel g.property
  have hh := eq_u_of_mem_kernel h.property
  change (g.val*h.val) = (h.val*g.val)
  rw [hg,hh,u_mul,u_mul,add_comm]

theorem conjugate_u (g : Weighted k n w) (v : Fin n → k) :
    g * u v * g⁻¹ = u (fun i => (↑g.a⁻¹ : k)^w i * v i) := by
  apply Weighted.ext
  · simp
  · funext i
    simp only [mul_x, mul_a, inv_x, u_x, u_a, mul_one]
    have h : (↑g.a⁻¹ : k)^w i * (↑g.a : k)^w i = 1 := by
      rw [← mul_pow]; simp
    calc
      _ = (↑g.a⁻¹ : k)^w i * v i +
          (1 - (↑g.a⁻¹ : k)^w i * (↑g.a : k)^w i) * g.x i := by ring
      _ = _ := by rw [h]; ring

theorem commutator_diag_u (a : kˣ) (v : Fin n → k) :
    ⁅(diag a : Weighted k n w), (u v : Weighted k n w)⁆ =
      u (fun i => ((↑a⁻¹ : k)^w i - 1) * v i) := by
  rw [commutatorElement_def, conjugate_u, u_inv, u_mul]
  ext <;> simp <;> ring

theorem commutator_le_kernel : commutator (Weighted k n w) ≤ kernel := by
  apply Subgroup.commutator_le.mpr
  intro g _ h _
  change (⁅g,h⁆).a = 1
  simp [commutatorElement_def]

noncomputable def quotientKernelEquiv :
    (Weighted k n w ⧸ kernel (k:=k) (w:=w)) ≃* kˣ :=
  QuotientGroup.quotientKerEquivOfSurjective sigma sigma_surjective

end Weighted
end MaoLu41
