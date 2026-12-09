import MaoLuExplicitLifts.PaperAutomorphisms

namespace MaoLuExplicitLifts
open MaoLuDG MaoLuExt MaoLuResolution CategoryTheory HomologicalComplex MonoidalCategory
noncomputable section
variable {R : Type} [CommRing R]

@[simp] theorem triangular1_sign (a b : R) (x : PaperAlgebra R) :
    signMap R (triangular1 a b x) = triangular1 a b (signMap R x) :=
  (homogeneousHom_sign _ (triangular1_gen_degree a b) x).symm

@[simp] theorem triangular2_sign (a b c : R) (x : PaperAlgebra R) :
    signMap R (triangular2 a b c x) = triangular2 a b c (signMap R x) :=
  (homogeneousHom_sign _ (triangular2_gen_degree a b c) x).symm

def triangularVector1Fun (a b : R) (v : F R 3) : F R 3 :=
  ![triangular1 a b (v 0),
    a • triangular1 a b (v 1) + b • triangular1 a b (v 2),
    a^2 • triangular1 a b (v 2)]

def triangularVector2Fun (a b c : R) (v : F R 4) : F R 4 :=
  ![triangular2 a b c (v 0),
    a • triangular2 a b c (v 1) + b • triangular2 a b c (v 2) + c • triangular2 a b c (v 3),
    a^2 • triangular2 a b c (v 2) + (2*a*b) • triangular2 a b c (v 3),
    a^3 • triangular2 a b c (v 3)]

def triangularVector1 (a b : R) : F R 3 →ₗ[R] F R 3 where
  toFun := triangularVector1Fun a b
  map_add' v w := by
    funext i
    fin_cases i <;> simp [triangularVector1Fun, map_add, smul_add] <;> module
  map_smul' r v := by
    funext i
    fin_cases i <;> simp [triangularVector1Fun, Pi.smul_apply, map_smul, smul_add] <;> module

def triangularVector2 (a b c : R) : F R 4 →ₗ[R] F R 4 where
  toFun := triangularVector2Fun a b c
  map_add' v w := by
    funext i
    fin_cases i <;> simp [triangularVector2Fun, map_add, smul_add] <;> module
  map_smul' r v := by
    funext i
    fin_cases i <;> simp [triangularVector2Fun, Pi.smul_apply, map_smul, smul_add] <;> module

theorem triangularVector1_semilinear (a b : R) (r : PaperAlgebra R) (v : F R 3) :
    triangularVector1 a b (r • v) = triangular1 a b r • triangularVector1 a b v := by
  funext i
  fin_cases i <;> simp [triangularVector1, triangularVector1Fun, Pi.smul_apply, smul_eq_mul,
    map_mul, mul_add, mul_smul_comm]

theorem triangularVector2_semilinear (a b c : R) (r : PaperAlgebra R) (v : F R 4) :
    triangularVector2 a b c (r • v) = triangular2 a b c r • triangularVector2 a b c v := by
  funext i
  fin_cases i <;> simp [triangularVector2, triangularVector2Fun, Pi.smul_apply, smul_eq_mul,
    map_mul, mul_add, mul_smul_comm]

theorem triangularVector1_d (a b : R) (v : F R 3) :
    df1 R (triangularVector1 a b v) = triangularVector1 a b (df1 R v) := by
  funext i
  fin_cases i <;> simp [triangularVector1, triangularVector1Fun, df1, map_add, map_smul, map_mul,
    triangular1_d, smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul] <;> module

theorem triangularVector2_d (a b c : R) (v : F R 4) :
    df2 R (triangularVector2 a b c v) = triangularVector2 a b c (df2 R v) := by
  funext i
  fin_cases i <;> simp [triangularVector2, triangularVector2Fun, df2, map_add, map_smul, map_mul,
    triangular2_d, smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul] <;> module

theorem triangularVector1_zDegree (a b : R) {q : ℤ} {v : F R 3} (hv : ZVectorDegree q v) :
    ZVectorDegree q (triangularVector1 a b v) := by
  intro i
  fin_cases i
  · exact homogeneousHom_zDegree _ (triangular1_gen_degree a b) (hv 0)
  · exact zDegree_add (zDegree_smul _ (homogeneousHom_zDegree _ (triangular1_gen_degree a b) (hv 1)))
      (zDegree_smul _ (homogeneousHom_zDegree _ (triangular1_gen_degree a b) (hv 2)))
  · exact zDegree_smul _ (homogeneousHom_zDegree _ (triangular1_gen_degree a b) (hv 2))

theorem triangularVector2_zDegree (a b c : R) {q : ℤ} {v : F R 4} (hv : ZVectorDegree q v) :
    ZVectorDegree q (triangularVector2 a b c v) := by
  intro i
  fin_cases i
  · exact homogeneousHom_zDegree _ (triangular2_gen_degree a b c) (hv 0)
  · exact zDegree_add
      (zDegree_add (zDegree_smul _ (homogeneousHom_zDegree _ (triangular2_gen_degree a b c) (hv 1)))
        (zDegree_smul _ (homogeneousHom_zDegree _ (triangular2_gen_degree a b c) (hv 2))))
      (zDegree_smul _ (homogeneousHom_zDegree _ (triangular2_gen_degree a b c) (hv 3)))
  · exact zDegree_add (zDegree_smul _ (homogeneousHom_zDegree _ (triangular2_gen_degree a b c) (hv 2)))
      (zDegree_smul _ (homogeneousHom_zDegree _ (triangular2_gen_degree a b c) (hv 3)))
  · exact zDegree_smul _ (homogeneousHom_zDegree _ (triangular2_gen_degree a b c) (hv 3))

end
end MaoLuExplicitLifts
