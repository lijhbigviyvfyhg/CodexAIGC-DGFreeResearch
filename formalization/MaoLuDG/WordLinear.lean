import MaoLuDG.Coefficients
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace MaoLuDG
open CodexAIGC
noncomputable section
variable {R L : Type} [CommRing R] [DecidableEq L]

def word (R : Type) [CommRing R] {L : Type} (w : List L) : FreeAlgebra R L :=
  (w.map (FreeAlgebra.ι R)).prod

@[simp] theorem word_nil : word R ([] : List L) = 1 := rfl
@[simp] theorem word_cons (a : L) (w : List L) :
    word R (a::w) = FreeAlgebra.ι R a * word R w := rfl

theorem word_induction {P : FreeAlgebra R L → Prop}
    (h0 : P 0) (hw : ∀ w, P (word R w))
    (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (r : R) x, P x → P (r • x)) (x : FreeAlgebra R L) : P x := by
  obtain ⟨q,rfl⟩ := (tensorEquivFree R L).surjective x
  refine Quotient.inductionOn q (fun p => ?_)
  change P (tensorEquivFree R L (TensorQuotient.classOf p))
  induction p with
  | nil => simpa using h0
  | cons t p ih =>
    rw [toFree_classOf_cons]
    exact ha _ _ (by simpa only [Algebra.smul_def,word] using hs t.scalar (word R t.word) (hw t.word)) ih

theorem linear_word_ext {M : Type} [AddCommGroup M] [Module R M]
    {f g : FreeAlgebra R L →ₗ[R] M} (h : ∀ w, f (word R w) = g (word R w)) : f = g := by
  ext x
  refine word_induction (P:=fun x => f x=g x) (by simp) h ?_ ?_ x
  · intro x y hx hy; simp [hx,hy]
  · intro r x hx; simp [hx]

def wordLinear {M : Type} [AddCommGroup M] [Module R M] (weight : List L → M) :
    FreeAlgebra R L →ₗ[R] M :=
  (Finsupp.linearCombination R (fun w : FreeMonoid L => weight w.toList)).comp
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid).toLinearMap

theorem expand_word (w : List L) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (word R w) =
      Finsupp.single (FreeMonoid.ofList w) (1:R) := by
  induction w with
  | nil => simp only [word_nil,map_one]; rfl
  | cons a w ih =>
    rw [word_cons,map_mul,ih]
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid,FreeMonoid.ofList_cons]

@[simp] theorem wordLinear_word {M : Type} [AddCommGroup M] [Module R M]
    (weight : List L → M) (w : List L) : wordLinear (R:=R) weight (word R w) = weight w := by
  change Finsupp.linearCombination R (fun u : FreeMonoid L => weight u.toList)
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (word R w)) = _
  rw [expand_word,Finsupp.linearCombination_single]
  simp

@[ext] theorem wordCoeff_ext {x y : FreeAlgebra R L}
    (h : ∀ w, wordCoeff w x = wordCoeff w y) : x = y := by
  obtain ⟨p,rfl⟩ := (tensorEquivFree R L).surjective x
  obtain ⟨q,rfl⟩ := (tensorEquivFree R L).surjective y
  apply congrArg (tensorEquivFree R L)
  refine Quotient.inductionOn₂ p q (fun p q h => ?_) h
  apply TensorQuotient.classOf_eq
  intro w
  have hw := h w
  change wordCoeff w (tensorEquivFree R L (TensorQuotient.classOf p)) =
    wordCoeff w (tensorEquivFree R L (TensorQuotient.classOf q)) at hw
  simpa only [wordCoeff_classOf] using hw

def headWeight (a : L) : List L → FreeAlgebra R L
  | [] => 0
  | b::w => if b=a then word R w else 0

def head (a : L) : FreeAlgebra R L →ₗ[R] FreeAlgebra R L := wordLinear (headWeight a)

@[simp] theorem head_word (a : L) (w : List L) : head a (word R w) = headWeight a w :=
  wordLinear_word _ _

@[simp] theorem head_gen_mul (a b : L) (x : FreeAlgebra R L) :
    head a (FreeAlgebra.ι R b*x) = if b=a then x else 0 := by
  refine word_induction (P:=fun x => head a (FreeAlgebra.ι R b*x) = if b=a then x else 0)
    (by simp) ?_ ?_ ?_ x
  · intro w
    rw [← word_cons,head_word]
    rfl
  · intro x y hx hy
    simp only [mul_add,map_add,hx,hy]
    split_ifs <;> simp
  · intro r x hx
    rw [mul_smul_comm,map_smul,hx]
    split_ifs <;> simp

theorem inDegree_word (w : List L) : InDegree w.length (word R w) := by
  refine ⟨KoszulSparseDerivation.singleton 1 w,lengthHomogeneous_singleton 1 w,?_⟩
  rw [← TensorQuotient.wordClass_eq_classOf,toFree_wordClass]
  rfl

theorem inDegree_induction {n : ℕ} {P : FreeAlgebra R L → Prop}
    (h0 : P 0) (hw : ∀ w, w.length=n → P (word R w))
    (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (r : R) x, P x → P (r • x)) {x : FreeAlgebra R L} (hx : InDegree n x) : P x := by
  rcases hx with ⟨p,hp,rfl⟩
  induction p with
  | nil => simpa using h0
  | cons t p ih =>
    rw [toFree_classOf_cons,← Algebra.smul_def]
    exact ha _ _ (hs t.scalar _ (hw t.word (hp t (by simp))))
      (ih (fun s hs => hp s (by simp [hs])))

theorem inDegree_neg {n : ℕ} {x : FreeAlgebra R L} (hx : InDegree n x) : InDegree n (-x) := by
  simpa only [neg_one_smul] using inDegree_smul (-1:R) hx

theorem inDegree_sub {n : ℕ} {x y : FreeAlgebra R L}
    (hx : InDegree n x) (hy : InDegree n y) : InDegree n (x-y) := by
  simpa only [sub_eq_add_neg] using inDegree_add hx (inDegree_neg hy)

theorem head_degree {n : ℕ} {x : FreeAlgebra R L} (hx : InDegree (n+1) x) (a : L) :
    InDegree n (head a x) := by
  rcases hx with ⟨p,hp,rfl⟩
  induction p with
  | nil => simp; exact inDegree_zero _
  | cons t p ih =>
    have ht := hp t (by simp)
    have hrest : LengthHomogeneous (n+1) p := fun s hs => hp s (by simp [hs])
    rw [toFree_classOf_cons,← Algebra.smul_def,map_add,map_smul]
    apply inDegree_add _ (ih hrest)
    apply inDegree_smul
    change InDegree n (head a (word R t.word))
    rw [head_word]
    cases hword : t.word with
    | nil => simp [hword] at ht
    | cons b w =>
      simp only [headWeight]
      split_ifs
      · have hlen : w.length=n := by simp [hword] at ht; omega
        simpa only [hlen] using (inDegree_word (R:=R) w)
      · exact inDegree_zero _

theorem degree_zero_scalar {x : FreeAlgebra R L} (hx : InDegree 0 x) :
    x = algebraMap R (FreeAlgebra R L) (wordCoeff [] x) := by
  apply wordCoeff_ext
  intro w
  have hm : algebraMap R (FreeAlgebra R L) (wordCoeff [] x) = wordCoeff [] x • word R ([] : List L) := by
    simp [Algebra.smul_def]
  rw [hm,map_smul]
  change wordCoeff w x = wordCoeff [] x • wordCoeff w (([].map (FreeAlgebra.ι R : L → FreeAlgebra R L)).prod)
  rw [wordCoeff_word]
  cases w with
  | nil => simp
  | cons a w => simp [wordCoeff_inDegree_eq_zero hx (a::w) (by simp)]

end
end MaoLuDG
