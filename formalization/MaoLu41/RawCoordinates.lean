import MaoLu41.Matrices

namespace MaoLu41
variable {k : Type*} [Field k]

theorem b1_mul (g h : G1 k) :
    b1 (g*h) = (g.a:k)*b1 h + b1 g*(h.a:k)^2 := by
  have ha : (g.a:k) ≠ 0 := Units.ne_zero _
  simp [b1,Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem b2_mul (g h : G2 k) :
    b2 (g*h) = (g.a:k)*b2 h + b2 g*(h.a:k)^2 := by
  have ha : (g.a:k) ≠ 0 := Units.ne_zero _
  simp [b2,weight2,Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem c2_mul (g h : G2 k) :
    c2 (g*h) = (g.a:k)*c2 h + 2*b2 g*(h.a:k)*b2 h + c2 g*(h.a:k)^3 := by
  have ha : (g.a:k) ≠ 0 := Units.ne_zero _
  simp [c2,weight2,b2,Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem b1_inv (g : G1 k) : b1 g⁻¹ = -b1 g/(g.a:k)^3 := by
  have ha : (g.a:k) ≠ 0 := Units.ne_zero _
  simp [b1,Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem b2_inv (g : G2 k) : b2 g⁻¹ = -b2 g/(g.a:k)^3 := by
  have ha : (g.a:k) ≠ 0 := Units.ne_zero _
  simp [b2,weight2,Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem c2_inv (g : G2 k) :
    c2 g⁻¹ = 2*(b2 g)^2/(g.a:k)^5-c2 g/(g.a:k)^4 := by
  have ha : (g.a:k) ≠ 0 := Units.ne_zero _
  simp [b2,c2,weight2,Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem mk1_mul (a d : kˣ) (b e : k) :
    mk1 a b * mk1 d e = mk1 (a*d) ((a:k)*e+b*(d:k)^2) := by
  rw [← mk1_parameters (mk1 a b * mk1 d e),b1_mul]
  simp

theorem mk2_mul (a d : kˣ) (b c e f : k) :
    mk2 a b c * mk2 d e f =
      mk2 (a*d) ((a:k)*e+b*(d:k)^2) ((a:k)*f+2*b*(d:k)*e+c*(d:k)^3) := by
  rw [← mk2_parameters (mk2 a b c * mk2 d e f),b2_mul,c2_mul]
  simp

theorem mk1_inv (a : kˣ) (b : k) : (mk1 a b)⁻¹ = mk1 a⁻¹ (-b/(a:k)^3) := by
  rw [← mk1_parameters (mk1 a b)⁻¹,b1_inv]
  simp

theorem mk2_inv (a : kˣ) (b c : k) :
    (mk2 a b c)⁻¹ = mk2 a⁻¹ (-b/(a:k)^3) (2*b^2/(a:k)^5-c/(a:k)^4) := by
  rw [← mk2_parameters (mk2 a b c)⁻¹,b2_inv,c2_inv]
  simp

@[simp] theorem matrix1_u1 (s : k) : matrix1 (u1 s) = !![1,s;0,1] := by
  simp [matrix1,b1]
@[simp] theorem matrix2_u2 (s t : k) :
    matrix2 (u2 s t) = !![1,s,t;0,1,2*s;0,0,1] := by
  simp [matrix2,b2,c2]

end MaoLu41
