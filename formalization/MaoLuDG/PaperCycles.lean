import MaoLuDG.NaturalDegree
import Mathlib.Tactic.Abel

namespace MaoLuDG
open CodexAIGC
variable {R : Type} [CommRing R]

@[simp] theorem freeTwist_gen (i : Fin 3) : freeTwist allOdd (gen R i) = -gen R i := by
  have h : InDegree 1 (gen R i) := inDegree_gen i
  simpa [allOdd] using freeTwist_inDegree h

theorem d1_mul (x y : PaperAlgebra R) :
    d1 R (x*y) = d1 R x*y + freeTwist allOdd x*d1 R y := freeD_leibniz allOdd (delta1 R) x y
theorem d2_mul (x y : PaperAlgebra R) :
    d2 R (x*y) = d2 R x*y + freeTwist allOdd x*d2 R y := freeD_leibniz allOdd (delta2 R) x y

def cycle1 (R : Type) [CommRing R] : PaperAlgebra R := gen R 0*gen R 2 + gen R 2*gen R 0
def cycle2 (R : Type) [CommRing R] : PaperAlgebra R :=
  gen R 0*gen R 0 + (gen R 1*gen R 2 + gen R 2*gen R 1)

theorem cycle1_closed : d1 R (cycle1 R) = 0 := by
  simp [cycle1,map_add,d1_mul,mul_assoc]

theorem cycle2_closed : d2 R (cycle2 R) = 0 := by
  simp only [cycle2,map_add,d2_mul,d2_gen0,d2_gen1,d2_gen2,freeTwist_gen,
    mul_zero,zero_mul,add_zero,zero_add,neg_mul,mul_add,add_mul,mul_assoc]
  abel

theorem cycle1_degree : InDegree 2 (cycle1 R) :=
  inDegree_add (inDegree_mul (inDegree_gen 0) (inDegree_gen 2))
    (inDegree_mul (inDegree_gen 2) (inDegree_gen 0))

theorem cycle2_degree : InDegree 2 (cycle2 R) :=
  inDegree_add (inDegree_mul (inDegree_gen 0) (inDegree_gen 0))
    (inDegree_add (inDegree_mul (inDegree_gen 1) (inDegree_gen 2))
      (inDegree_mul (inDegree_gen 2) (inDegree_gen 1)))

theorem z_squared_boundary1 : gen R 2*gen R 2 ∈ LinearMap.range (d1 R) := ⟨gen R 0,d1_gen0⟩
theorem z_squared_boundary2 : gen R 2*gen R 2 ∈ LinearMap.range (d2 R) := ⟨gen R 0,d2_gen0⟩

end MaoLuDG
