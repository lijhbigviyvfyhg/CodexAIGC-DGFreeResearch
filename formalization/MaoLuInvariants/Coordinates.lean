import MaoLuInvariants.Truncated

namespace MaoLuInvariants
open MaoLuExt Polynomial Module
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R]

theorem expand3 (x : Truncated R 3) :
    x=algebraMap R _ (coord 0 x)+coord 1 x • root R 3+coord 2 x • (root R 3)^2 := by
  conv_lhs => rw [expand x]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Fin.sum_univ_zero,add_zero,pow_zero,pow_one]
  rw [← Algebra.algebraMap_eq_smul_one]
  norm_num [add_assoc] <;> rfl

theorem expand4 (x : Truncated R 4) :
    x=algebraMap R _ (coord 0 x)+coord 1 x • root R 4+coord 2 x • (root R 4)^2+
      coord 3 x • (root R 4)^3 := by
  conv_lhs => rw [expand x]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Fin.sum_univ_zero,add_zero,pow_zero,pow_one]
  rw [← Algebra.algebraMap_eq_smul_one]
  norm_num [add_assoc] <;> rfl

theorem coords_mul3 (x y : Truncated R 3) :
    coord 0 (x*y)=coord 0 x*coord 0 y ∧
    coord 1 (x*y)=coord 0 x*coord 1 y+coord 1 x*coord 0 y ∧
    coord 2 (x*y)=coord 0 x*coord 2 y+coord 1 x*coord 1 y+coord 2 x*coord 0 y := by
  simp [coord_mul,Fin.sum_univ_succ,add_assoc]

theorem coords_mul4 (x y : Truncated R 4) :
    coord 0 (x*y)=coord 0 x*coord 0 y ∧
    coord 1 (x*y)=coord 0 x*coord 1 y+coord 1 x*coord 0 y ∧
    coord 2 (x*y)=coord 0 x*coord 2 y+coord 1 x*coord 1 y+coord 2 x*coord 0 y ∧
    coord 3 (x*y)=coord 0 x*coord 3 y+coord 1 x*coord 2 y+coord 2 x*coord 1 y+coord 3 x*coord 0 y := by
  simp [coord_mul,Fin.sum_univ_succ,add_assoc]

def parameter3 (a b : R) : Truncated R 3 := a • root R 3+b • (root R 3)^2
def parameter4 (a b c : R) : Truncated R 4 := a • root R 4+b • (root R 4)^2+c • (root R 4)^3

@[simp] theorem coord_parameter3 (j : Fin 3) (a b : R) :
    coord j (parameter3 a b)=![0,a,b] j := by
  fin_cases j <;> simp [parameter3,coord_pow]

@[simp] theorem coord_parameter4 (j : Fin 4) (a b c : R) :
    coord j (parameter4 a b c)=![0,a,b,c] j := by
  fin_cases j <;> simp [parameter4,coord_pow]

theorem parameter3_cube (a b : R) : (parameter3 a b)^3=0 := by
  apply coord_ext
  intro j
  rw [show (parameter3 a b)^3=parameter3 a b*parameter3 a b*parameter3 a b by ring]
  fin_cases j <;>
    simp [(coords_mul3 _ _).1,(coords_mul3 _ _).2.1,(coords_mul3 _ _).2.2]

theorem parameter4_fourth (a b c : R) : (parameter4 a b c)^4=0 := by
  apply coord_ext
  intro j
  rw [show (parameter4 a b c)^4=((parameter4 a b c)^2)^2 by ring,pow_two]
  fin_cases j <;>
    simp [pow_two,(coords_mul4 _ _).1,(coords_mul4 _ _).2.1,(coords_mul4 _ _).2.2.1,(coords_mul4 _ _).2.2.2]

end
end MaoLuInvariants
