import MaoLuExplicitLifts.HomogeneousMaps

namespace MaoLuExplicitLifts
open MaoLuDG MaoLuExt MaoLuResolution CategoryTheory HomologicalComplex MonoidalCategory
noncomputable section
variable {R : Type} [CommRing R]

def triangular1 (a b : R) : PaperAlgebra R →ₐ[R] PaperAlgebra R :=
  FreeAlgebra.lift R ![a^2 • gen R 0 + b • gen R 2, gen R 1, a • gen R 2]

def triangular2 (a b c : R) : PaperAlgebra R →ₐ[R] PaperAlgebra R :=
  FreeAlgebra.lift R ![a^2 • gen R 0 + b • gen R 2,
    a^3 • gen R 1 + (2*a*b) • gen R 0 + c • gen R 2, a • gen R 2]

@[simp] theorem triangular1_gen (a b : R) (i : Fin 3) :
    triangular1 a b (gen R i) = ![a^2 • gen R 0 + b • gen R 2, gen R 1, a • gen R 2] i := by
  simp only [triangular1, gen, FreeAlgebra.lift_ι_apply]

@[simp] theorem triangular2_gen (a b c : R) (i : Fin 3) :
    triangular2 a b c (gen R i) = ![a^2 • gen R 0 + b • gen R 2,
      a^3 • gen R 1 + (2*a*b) • gen R 0 + c • gen R 2, a • gen R 2] i := by
  simp only [triangular2, gen, FreeAlgebra.lift_ι_apply]

theorem triangular1_gen_degree (a b : R) (i : Fin 3) : InDegree 1 (triangular1 a b (gen R i)) := by
  rw [triangular1_gen]
  fin_cases i
  · exact inDegree_add (inDegree_smul _ (inDegree_gen 0)) (inDegree_smul _ (inDegree_gen 2))
  · exact inDegree_gen 1
  · exact inDegree_smul _ (inDegree_gen 2)

theorem triangular2_gen_degree (a b c : R) (i : Fin 3) : InDegree 1 (triangular2 a b c (gen R i)) := by
  rw [triangular2_gen]
  fin_cases i
  · exact inDegree_add (inDegree_smul _ (inDegree_gen 0)) (inDegree_smul _ (inDegree_gen 2))
  · exact inDegree_add
      (inDegree_add (inDegree_smul _ (inDegree_gen 1)) (inDegree_smul _ (inDegree_gen 0)))
      (inDegree_smul _ (inDegree_gen 2))
  · exact inDegree_smul _ (inDegree_gen 2)

theorem triangular1_d (a b : R) (x : PaperAlgebra R) :
    d1 R (triangular1 a b x) = triangular1 a b (d1 R x) := by
  apply homogeneousHom_d (data1 R) (data1 R) _ (triangular1_gen_degree a b) _ x
  intro i
  change d1 R (triangular1 a b (gen R i)) = triangular1 a b (d1 R (gen R i))
  fin_cases i <;> simp [triangular1_gen, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]

theorem triangular2_d (a b c : R) (x : PaperAlgebra R) :
    d2 R (triangular2 a b c x) = triangular2 a b c (d2 R x) := by
  apply homogeneousHom_d (data2 R) (data2 R) _ (triangular2_gen_degree a b c) _ x
  intro i
  change d2 R (triangular2 a b c (gen R i)) = triangular2 a b c (d2 R (gen R i))
  fin_cases i <;> simp [triangular2_gen, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    pow_two, pow_succ, mul_add, add_mul, smul_add, add_smul] <;> module

theorem triangular1_comp (a b u v : R) :
    (triangular1 a b).comp (triangular1 u v) = triangular1 (a*u) (u^2*b+a*v) := by
  apply FreeAlgebra.hom_ext
  funext i
  change triangular1 a b (triangular1 u v (gen R i)) = triangular1 (a*u) (u^2*b+a*v) (gen R i)
  fin_cases i <;> simp [triangular1_gen, map_smul, smul_add, smul_smul, add_smul, pow_succ] <;> module

theorem triangular2_comp (a b c u v w : R) :
    (triangular2 a b c).comp (triangular2 u v w) =
      triangular2 (a*u) (u^2*b+a*v) (u^3*c+2*u*v*b+a*w) := by
  apply FreeAlgebra.hom_ext
  funext i
  change triangular2 a b c (triangular2 u v w (gen R i)) =
    triangular2 (a*u) (u^2*b+a*v) (u^3*c+2*u*v*b+a*w) (gen R i)
  fin_cases i <;> simp [triangular2_gen, map_smul, smul_add, smul_smul, add_smul, pow_succ] <;> module

theorem triangular1_one : triangular1 (1:R) 0 = AlgHom.id R (PaperAlgebra R) := by
  apply FreeAlgebra.hom_ext
  funext i
  change triangular1 (1:R) 0 (gen R i) = gen R i
  fin_cases i <;> simp

theorem triangular2_one : triangular2 (1:R) 0 0 = AlgHom.id R (PaperAlgebra R) := by
  apply FreeAlgebra.hom_ext
  funext i
  change triangular2 (1:R) 0 0 (gen R i) = gen R i
  fin_cases i <;> simp


end
end MaoLuExplicitLifts
