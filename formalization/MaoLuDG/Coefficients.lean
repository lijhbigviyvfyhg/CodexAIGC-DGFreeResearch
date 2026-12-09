import MaoLuDG.NaturalDegree

namespace MaoLuDG
open CodexAIGC KoszulSparseDerivation
variable {R L : Type} [CommRing R] [DecidableEq L]

/-- A word coefficient, descended through the proved coefficient quotient. -/
def quotientCoeff (w : List L) : Tensor R L →ₗ[R] R where
  toFun x := Quotient.liftOn x (fun p => coeff p w) (fun _ _ h => h w)
  map_add' x y := by
    refine Quotient.inductionOn₂ x y (fun p q => ?_)
    exact coeff_addPoly p q w
  map_smul' r x := by
    refine Quotient.inductionOn x (fun p => ?_)
    have h : r • (⟦p⟧ : Tensor R L) = TensorQuotient.classOf (scalePoly r p) :=
      (classOf_scale r p).symm
    rw [h]
    exact coeff_scalePoly r p w

@[simp] theorem quotientCoeff_classOf (w : List L) (p : Poly R L) :
    quotientCoeff w (TensorQuotient.classOf p) = coeff p w := rfl

/-- Coefficients of actual Mathlib free-algebra elements. -/
def wordCoeff (w : List L) : FreeAlgebra R L →ₗ[R] R :=
  (quotientCoeff w).comp (tensorEquivFree R L).symm.toLinearMap

@[simp] theorem wordCoeff_classOf (w : List L) (p : Poly R L) :
    wordCoeff w (tensorEquivFree R L (TensorQuotient.classOf p)) = coeff p w := by
  change quotientCoeff w ((tensorEquivFree R L).symm
    (tensorEquivFree R L (TensorQuotient.classOf p))) = _
  rw [AlgEquiv.symm_apply_apply,quotientCoeff_classOf]

@[simp] theorem wordCoeff_word (w u : List L) :
    wordCoeff w ((u.map (FreeAlgebra.ι R)).prod) = if u = w then 1 else 0 := by
  rw [← toFree_wordClass,TensorQuotient.wordClass_eq_classOf,wordCoeff_classOf]
  simp [KoszulSparseDerivation.singleton,coeff]

theorem freeD_classOf (parity : L → Bool) (delta : L → Poly R L) (p : Poly R L) :
    freeD parity delta (tensorEquivFree R L (TensorQuotient.classOf p)) =
      tensorEquivFree R L (TensorQuotient.classOf (dPoly parity delta p)) := by
  change tensorEquivFree R L (TensorQuotient.quotientD parity delta
    ((tensorEquivFree R L).symm (tensorEquivFree R L (TensorQuotient.classOf p)))) = _
  rw [AlgEquiv.symm_apply_apply,TensorQuotient.quotientD_classOf]

theorem coeff_lengthHomogeneous_eq_zero {n : ℕ} {p : Poly R L}
    (hp : LengthHomogeneous n p) (w : List L) (hw : w.length ≠ n) : coeff p w = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have ht : t.word ≠ w := by
      intro h
      apply hw
      rw [← h]
      exact hp t (by simp)
    simp only [coeff,if_neg ht,zero_add]
    apply ih
    intro s hs
    exact hp s (by simp [hs])

theorem wordCoeff_inDegree_eq_zero {n : ℕ} {x : FreeAlgebra R L}
    (hx : InDegree n x) (w : List L) (hw : w.length ≠ n) : wordCoeff w x = 0 := by
  rcases hx with ⟨p,hp,rfl⟩
  rw [wordCoeff_classOf]
  exact coeff_lengthHomogeneous_eq_zero hp w hw

/-- For a quadratic differential, only generator inputs can contribute a word of length two.
This statement rules out boundaries from arbitrary inhomogeneous finite sums. -/
theorem coeff_dWord_short (parity : L → Bool) (delta : L → Poly R L)
    (hq : ∀ a, LengthHomogeneous 2 (delta a)) (w : List L) (hw : w.length ≤ 2)
    (hδ : ∀ a, coeff (delta a) w = 0) (u : List L) : coeff (dWord parity delta u) w = 0 := by
  cases u with
  | nil => rfl
  | cons a u =>
    cases u with
    | nil => simpa [dWord_singleton] using hδ a
    | cons b u =>
      apply coeff_lengthHomogeneous_eq_zero (dWord_lengthHomogeneous parity delta hq _) w
      simp only [List.length_cons]
      omega

theorem coeff_dPoly_short (parity : L → Bool) (delta : L → Poly R L)
    (hq : ∀ a, LengthHomogeneous 2 (delta a)) (w : List L) (hw : w.length ≤ 2)
    (hδ : ∀ a, coeff (delta a) w = 0) (p : Poly R L) : coeff (dPoly parity delta p) w = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [dPoly_cons,coeff_addPoly,coeff_scalePoly,coeff_dWord_short parity delta hq w hw hδ,ih]
    simp

theorem wordCoeff_range_freeD_eq_zero (parity : L → Bool) (delta : L → Poly R L)
    (hq : ∀ a, LengthHomogeneous 2 (delta a)) (w : List L) (hw : w.length ≤ 2)
    (hδ : ∀ a, coeff (delta a) w = 0) {x : FreeAlgebra R L}
    (hx : x ∈ LinearMap.range (freeD parity delta)) : wordCoeff w x = 0 := by
  rcases hx with ⟨y,rfl⟩
  obtain ⟨q,rfl⟩ := (tensorEquivFree R L).surjective y
  refine Quotient.inductionOn q (fun p => ?_)
  change wordCoeff w (freeD parity delta (tensorEquivFree R L (TensorQuotient.classOf p))) = 0
  rw [freeD_classOf,wordCoeff_classOf]
  exact coeff_dPoly_short parity delta hq w hw hδ p

end MaoLuDG
