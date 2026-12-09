import MaoLuDG.Grading
import MaoLuDG.PaperCycles

namespace MaoLuDG
open CodexAIGC KoszulSparseDerivation
noncomputable section
variable {R : Type} [CommRing R]

@[simp] theorem head_one (i : Fin 3) : head i (1 : PaperAlgebra R) = 0 := by
  simpa only [word_nil,headWeight] using (head_word (R:=R) i [])

@[simp] theorem head_paper_gen_mul (i j : Fin 3) (x : PaperAlgebra R) :
    head i (gen R j*x) = if j=i then x else 0 := head_gen_mul i j x

@[simp] theorem wordCoeff_one (w : List (Fin 3)) :
    wordCoeff w (1 : PaperAlgebra R) = if []=w then 1 else 0 := by
  simpa only [List.map_nil,List.prod_nil] using (wordCoeff_word (R:=R) w [])

theorem freeD_scalar {L : Type} [DecidableEq L] (parity : L → Bool)
    (delta : L → Poly R L) (r : R) : freeD parity delta (algebraMap R (FreeAlgebra R L) r) = 0 := by
  have h : algebraMap R (FreeAlgebra R L) r =
      tensorEquivFree R L (TensorQuotient.classOf (KoszulSparseDerivation.singleton r [])) := by
    simp [KoszulSparseDerivation.singleton]
  rw [h,freeD_classOf]
  simp [dPoly_singleton,dWord,scalePoly]

@[simp] theorem d1_scalar (r : R) : d1 R (algebraMap R (PaperAlgebra R) r) = 0 :=
  freeD_scalar allOdd (delta1 R) r
@[simp] theorem d2_scalar (r : R) : d2 R (algebraMap R (PaperAlgebra R) r) = 0 :=
  freeD_scalar allOdd (delta2 R) r
@[simp] theorem d1_one : d1 R 1 = 0 := by simpa using d1_scalar (R:=R) 1
@[simp] theorem d2_one : d2 R 1 = 0 := by simpa using d2_scalar (R:=R) 1

def prefixMap (i : Fin 3) : PaperAlgebra R →ₗ[R] PaperAlgebra R := LinearMap.mulLeft R (gen R i)
def scalarPart : PaperAlgebra R →ₗ[R] PaperAlgebra R :=
  (Algebra.linearMap R (PaperAlgebra R)).comp (wordCoeff [])

theorem front_decomposition (x : PaperAlgebra R) :
    x = algebraMap R (PaperAlgebra R) (wordCoeff [] x) +
      (gen R 0*head 0 x + gen R 1*head 1 x + gen R 2*head 2 x) := by
  have h : (LinearMap.id : PaperAlgebra R →ₗ[R] PaperAlgebra R) =
      scalarPart + (prefixMap 0).comp (head 0) + (prefixMap 1).comp (head 1) + (prefixMap 2).comp (head 2) := by
    apply linear_word_ext
    intro w
    cases w with
    | nil => simp [scalarPart,prefixMap,word,head_word,headWeight]
    | cons a w =>
      change word R (a::w) = algebraMap R (PaperAlgebra R) (wordCoeff [] (word R (a::w))) +
        gen R 0*head 0 (word R (a::w)) + gen R 1*head 1 (word R (a::w)) + gen R 2*head 2 (word R (a::w))
      have hz : wordCoeff [] (word R (a::w)) = (0:R) := by
        exact wordCoeff_word (R:=R) [] (a::w)
      rw [hz]
      fin_cases a <;> simp [word_cons,head_word,headWeight,gen]
  simpa only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,prefixMap,LinearMap.mulLeft_apply,
    scalarPart,Algebra.linearMap_apply,add_assoc] using DFunLike.congr_fun h x

theorem front_decomposition_positive {n : ℕ} {x : PaperAlgebra R} (hx : InDegree (n+1) x) :
    x = gen R 0*head 0 x + gen R 1*head 1 x + gen R 2*head 2 x := by
  simpa [wordCoeff_inDegree_eq_zero hx [] (by simp)] using front_decomposition x

theorem d1_head0 (x : PaperAlgebra R) : head 0 (d1 R x) = -d1 R (head 0 x) := by
  have h : (head 0).comp (d1 R) = -((d1 R).comp (head 0)) := by
    apply linear_word_ext
    intro w
    cases w with
    | nil => simp [word,head_word,headWeight]
    | cons a w =>
      change head 0 (d1 R (gen R a*word R w)) = -d1 R (head 0 (gen R a*word R w))
      fin_cases a <;> simp [d1_mul,mul_assoc,neg_mul,sub_eq_add_neg,head_gen_mul]
  exact DFunLike.congr_fun h x

theorem d1_head1 (x : PaperAlgebra R) : head 1 (d1 R x) = gen R 1*head 1 x-d1 R (head 1 x) := by
  have h : (head 1).comp (d1 R) = (prefixMap 1).comp (head 1) - (d1 R).comp (head 1) := by
    apply linear_word_ext
    intro w
    cases w with
    | nil => simp [word,head_word,headWeight,prefixMap]
    | cons a w =>
      change head 1 (d1 R (gen R a*word R w)) = gen R 1*head 1 (gen R a*word R w)-d1 R (head 1 (gen R a*word R w))
      fin_cases a <;> simp [d1_mul,mul_assoc,neg_mul,sub_eq_add_neg,head_gen_mul]
  exact DFunLike.congr_fun h x

theorem d1_head2 (x : PaperAlgebra R) : head 2 (d1 R x) = gen R 2*head 0 x-d1 R (head 2 x) := by
  have h : (head 2).comp (d1 R) = (prefixMap 2).comp (head 0) - (d1 R).comp (head 2) := by
    apply linear_word_ext
    intro w
    cases w with
    | nil => simp [word,head_word,headWeight,prefixMap]
    | cons a w =>
      change head 2 (d1 R (gen R a*word R w)) = gen R 2*head 0 (gen R a*word R w)-d1 R (head 2 (gen R a*word R w))
      fin_cases a <;> simp [d1_mul,mul_assoc,neg_mul,sub_eq_add_neg,head_gen_mul]
  exact DFunLike.congr_fun h x

theorem d2_head0 (x : PaperAlgebra R) : head 0 (d2 R x) = gen R 2*head 1 x-d2 R (head 0 x) := by
  have h : (head 0).comp (d2 R) = (prefixMap 2).comp (head 1) - (d2 R).comp (head 0) := by
    apply linear_word_ext
    intro w
    cases w with
    | nil => simp [word,head_word,headWeight,prefixMap]
    | cons a w =>
      change head 0 (d2 R (gen R a*word R w)) = gen R 2*head 1 (gen R a*word R w)-d2 R (head 0 (gen R a*word R w))
      fin_cases a <;> simp [d2_mul,mul_assoc,neg_mul,sub_eq_add_neg,head_gen_mul,mul_add,add_mul]
  exact DFunLike.congr_fun h x

theorem d2_head1 (x : PaperAlgebra R) : head 1 (d2 R x) = -d2 R (head 1 x) := by
  have h : (head 1).comp (d2 R) = -((d2 R).comp (head 1)) := by
    apply linear_word_ext
    intro w
    cases w with
    | nil => simp [word,head_word,headWeight]
    | cons a w =>
      change head 1 (d2 R (gen R a*word R w)) = -d2 R (head 1 (gen R a*word R w))
      fin_cases a <;> simp [d2_mul,mul_assoc,neg_mul,sub_eq_add_neg,head_gen_mul,mul_add,add_mul]
  exact DFunLike.congr_fun h x

theorem d2_head2 (x : PaperAlgebra R) :
    head 2 (d2 R x) = gen R 2*head 0 x + gen R 0*head 1 x-d2 R (head 2 x) := by
  have h : (head 2).comp (d2 R) =
      (prefixMap 2).comp (head 0) + (prefixMap 0).comp (head 1) - (d2 R).comp (head 2) := by
    apply linear_word_ext
    intro w
    cases w with
    | nil => simp [word,head_word,headWeight,prefixMap]
    | cons a w =>
      change head 2 (d2 R (gen R a*word R w)) =
        gen R 2*head 0 (gen R a*word R w)+gen R 0*head 1 (gen R a*word R w)-d2 R (head 2 (gen R a*word R w))
      fin_cases a <;> simp [d2_mul,mul_assoc,neg_mul,sub_eq_add_neg,head_gen_mul,mul_add,add_mul]
  exact DFunLike.congr_fun h x

theorem d1_cycle_components {x : PaperAlgebra R} (hx : d1 R x=0) :
    d1 R (head 0 x)=0 ∧ d1 R (head 1 x)=gen R 1*head 1 x ∧
      d1 R (head 2 x)=gen R 2*head 0 x := by
  have h0:=d1_head0 x;have h1:=d1_head1 x;have h2:=d1_head2 x
  rw [hx,map_zero] at h0 h1 h2
  exact ⟨neg_eq_zero.mp h0.symm,(sub_eq_zero.mp h1.symm).symm,(sub_eq_zero.mp h2.symm).symm⟩

theorem d2_cycle_components {x : PaperAlgebra R} (hx : d2 R x=0) :
    d2 R (head 0 x)=gen R 2*head 1 x ∧ d2 R (head 1 x)=0 ∧
      d2 R (head 2 x)=gen R 2*head 0 x+gen R 0*head 1 x := by
  have h0:=d2_head0 x;have h1:=d2_head1 x;have h2:=d2_head2 x
  rw [hx,map_zero] at h0 h1 h2
  exact ⟨(sub_eq_zero.mp h0.symm).symm,neg_eq_zero.mp h1.symm,(sub_eq_zero.mp h2.symm).symm⟩

end
end MaoLuDG
