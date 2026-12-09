import MaoLu41.Coordinates

namespace MaoLu41
variable {k : Type*} [Field k]

/-- The first unipotent kernel is the full additive field group. -/
def linearizeK1 : K1 (k:=k) ≃* Multiplicative k where
  toFun g := Multiplicative.ofAdd (g.val.x 0)
  invFun s := ⟨u1 s.toAdd,by simp⟩
  left_inv g := by
    apply Subtype.ext
    exact (kernel1_param g.property).symm
  right_inv _ := rfl
  map_mul' g h := by
    change (g.val*h.val).x 0 = g.val.x 0 + h.val.x 0
    simp [show g.val.a = 1 from g.property]

/-- The raw parameter t is sent to t-s²; this is a group isomorphism, not an assumed addition law. -/
def linearizeK2 : K2 (k:=k) ≃* Multiplicative (k×k) where
  toFun g := Multiplicative.ofAdd (g.val.x 0,g.val.x 1)
  invFun v := ⟨Weighted.u ![v.toAdd.1,v.toAdd.2],rfl⟩
  left_inv g := by
    apply Subtype.ext
    apply Weighted.ext
    · exact g.property.symm
    · funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' g h := by
    change ((g.val*h.val).x 0,(g.val*h.val).x 1) =
      (g.val.x 0+h.val.x 0,g.val.x 1+h.val.x 1)
    simp [show g.val.a = 1 from g.property]

theorem linearizeK2_u2 (s t : k) :
    linearizeK2 ⟨u2 s t,by simp⟩ = Multiplicative.ofAdd (s,t-s^2) := rfl

def kernelConj2 (g : G2 k) (z : K2 (k:=k)) : K2 (k:=k) :=
  ⟨g*z.val*g⁻¹,by change (g*z.val*g⁻¹).a = 1; simp [show z.val.a = 1 from z.property]⟩

theorem linearizeK2_conjugate (g : G2 k) (z : K2 (k:=k)) :
    linearizeK2 (kernelConj2 g z) = Multiplicative.ofAdd
      ((↑g.a⁻¹:k)*(linearizeK2 z).toAdd.1,
       (↑g.a⁻¹:k)^2*(linearizeK2 z).toAdd.2) := by
  change ((g*z.val*g⁻¹).x 0,(g*z.val*g⁻¹).x 1) =
    ((↑g.a⁻¹:k)*z.val.x 0,(↑g.a⁻¹:k)^2*z.val.x 1)
  rw [Weighted.eq_u_of_mem_kernel (show z.val ∈ Weighted.kernel from z.property),Weighted.conjugate_u]
  simp [weight2]

end MaoLu41
