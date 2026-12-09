import MaoLu41.Weighted
import Mathlib.Data.Matrix.Notation

namespace MaoLu41

def weight2 (i : Fin 2) : ℕ := if i = 0 then 1 else 2

abbrev G1 (k : Type*) [Field k] := Weighted k 1 (fun _ => 1)
abbrev G2 (k : Type*) [Field k] := Weighted k 2 weight2

variable {k : Type*} [Field k]

def u1 (s : k) : G1 k := Weighted.u (fun _ => s)
def u2 (s t : k) : G2 k := Weighted.u ![s, t-s^2]

def sigma1 : G1 k →* kˣ := Weighted.sigma
def sigma2 : G2 k →* kˣ := Weighted.sigma
def K1 : Subgroup (G1 k) := Weighted.kernel
def K2 : Subgroup (G2 k) := Weighted.kernel

instance : (K1 (k:=k)).Normal := inferInstanceAs (Weighted.kernel (k:=k) (w:=fun _ : Fin 1 => 1)).Normal
instance : (K2 (k:=k)).Normal := inferInstanceAs (Weighted.kernel (k:=k) (w:=weight2)).Normal

@[simp] theorem mem_K1 (g : G1 k) : g ∈ K1 ↔ g.a = 1 := Iff.rfl
@[simp] theorem mem_K2 (g : G2 k) : g ∈ K2 ↔ g.a = 1 := Iff.rfl
@[simp] theorem u1_a (s : k) : (u1 s).a = 1 := rfl
@[simp] theorem u1_x (s : k) (i : Fin 1) : (u1 s).x i = s := rfl
@[simp] theorem u2_a (s t : k) : (u2 s t).a = 1 := rfl
@[simp] theorem u2_x0 (s t : k) : (u2 s t).x 0 = s := rfl
@[simp] theorem u2_x1 (s t : k) : (u2 s t).x 1 = t-s^2 := rfl

theorem u1_injective : Function.Injective (u1 : k → G1 k) := by
  intro s t h; exact congrArg (fun g => g.x 0) h

theorem u2_injective : Function.Injective (fun p : k×k => u2 p.1 p.2) := by
  intro p q h
  have hs : p.1=q.1 := congrArg (fun g => g.x 0) h
  have ht : p.2-p.1^2=q.2-q.1^2 := congrArg (fun g => g.x 1) h
  apply Prod.ext hs
  rw [hs] at ht
  exact sub_left_injective ht

theorem kernel1_param {g : G1 k} (h : g ∈ K1) : g = u1 (g.x 0) := by
  apply Weighted.ext
  · exact h
  funext i; fin_cases i; rfl

theorem kernel2_param {g : G2 k} (h : g ∈ K2) :
    g = u2 (g.x 0) (g.x 1 + (g.x 0)^2) := by
  apply Weighted.ext
  · exact h
  funext i; fin_cases i <;> simp

@[simp] theorem u1_zero : u1 (0:k) = 1 := by ext <;> simp
@[simp] theorem u2_zero : u2 (0:k) 0 = 1 := by
  apply Weighted.ext
  · rfl
  funext i; fin_cases i <;> simp

@[simp] theorem u1_mul (s t : k) : u1 s * u1 t = u1 (s+t) := by ext <;> simp
theorem u2_mul (s t s' t' : k) :
    u2 s t * u2 s' t' = u2 (s+s') (t+t'+2*s*s') := by
  apply Weighted.ext (by simp)
  funext i; fin_cases i <;> simp [Weighted.mul_x,weight2] <;> ring

theorem u1_inv (s : k) : (u1 s)⁻¹ = u1 (-s) := by ext <;> simp
theorem u2_inv (s t : k) : (u2 s t)⁻¹ = u2 (-s) (2*s^2-t) := by
  apply Weighted.ext (by simp)
  funext i; fin_cases i <;> simp [Weighted.inv_x,weight2] <;> ring

theorem conjugate_u1 (g : G1 k) (s : k) :
    g*u1 s*g⁻¹ = u1 ((↑g.a⁻¹:k)*s) := by
  rw [u1,Weighted.conjugate_u]
  apply Weighted.ext
  · rfl
  funext i; simp [u1]

theorem conjugate_u2 (g : G2 k) (s t : k) :
    g*u2 s t*g⁻¹ = u2 ((↑g.a⁻¹:k)*s) ((↑g.a⁻¹:k)^2*t) := by
  rw [u2,Weighted.conjugate_u]
  apply Weighted.ext
  · rfl
  funext i; fin_cases i <;> simp [weight2,u2] <;> ring

def b1 (g : G1 k) : k := g.x 0 * (↑g.a:k)^2
def b2 (g : G2 k) : k := g.x 0 * (↑g.a:k)^2
def c2 (g : G2 k) : k := (g.x 1 + (g.x 0)^2) * (↑g.a:k)^3

def mk1 (a : kˣ) (b : k) : G1 k := ⟨a, fun _ => b/(↑a:k)^2⟩
def mk2 (a : kˣ) (b c : k) : G2 k := ⟨a, ![b/(↑a:k)^2,c/(↑a:k)^3-(b/(↑a:k)^2)^2]⟩

@[simp] theorem mk1_a (a : kˣ) (b : k) : (mk1 a b).a = a := rfl
@[simp] theorem mk2_a (a : kˣ) (b c : k) : (mk2 a b c).a = a := rfl
@[simp] theorem b1_mk1 (a : kˣ) (b : k) : b1 (mk1 a b) = b := by simp [b1,mk1]
@[simp] theorem b2_mk2 (a : kˣ) (b c : k) : b2 (mk2 a b c) = b := by simp [b2,mk2]
@[simp] theorem c2_mk2 (a : kˣ) (b c : k) : c2 (mk2 a b c) = c := by simp [c2,mk2]

theorem mk1_parameters (g : G1 k) : mk1 g.a (b1 g) = g := by
  apply Weighted.ext
  · rfl
  funext i; fin_cases i; simp [mk1,b1]

theorem mk2_parameters (g : G2 k) : mk2 g.a (b2 g) (c2 g) = g := by
  apply Weighted.ext
  · rfl
  funext i; fin_cases i <;> simp [mk2,b2,c2]

theorem sigma1_surjective : Function.Surjective (sigma1 : G1 k →* kˣ) := Weighted.sigma_surjective
theorem sigma2_surjective : Function.Surjective (sigma2 : G2 k →* kˣ) := Weighted.sigma_surjective

noncomputable def quotientK1Equiv : (G1 k ⧸ K1) ≃* kˣ := Weighted.quotientKernelEquiv
noncomputable def quotientK2Equiv : (G2 k ⧸ K2) ≃* kˣ := Weighted.quotientKernelEquiv

end MaoLu41
