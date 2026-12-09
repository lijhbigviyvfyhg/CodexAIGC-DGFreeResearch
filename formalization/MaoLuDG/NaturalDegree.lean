import MaoLuDG.PaperExamples

namespace MaoLuDG
open CodexAIGC KoszulSparseDerivation

variable {R L : Type} [CommRing R] [DecidableEq L]

def LengthHomogeneous (n : ℕ) (p : Poly R L) : Prop :=
  ∀ t : Term R L, t ∈ p → t.word.length = n

theorem lengthHomogeneous_nil (n : ℕ) : LengthHomogeneous n ([] : Poly R L) := by
  intro t ht; cases ht

theorem lengthHomogeneous_singleton (r : R) (w : List L) :
    LengthHomogeneous w.length (KoszulSparseDerivation.singleton r w) := by
  intro t ht; simp [KoszulSparseDerivation.singleton] at ht; subst t; rfl

theorem lengthHomogeneous_add {n : ℕ} {p q : Poly R L}
    (hp : LengthHomogeneous n p) (hq : LengthHomogeneous n q) : LengthHomogeneous n (addPoly p q) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hp t h
  · exact hq t h

theorem lengthHomogeneous_scale (r : R) {n : ℕ} {p : Poly R L}
    (hp : LengthHomogeneous n p) : LengthHomogeneous n (scalePoly r p) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨s,hs,rfl⟩
  exact hp s hs

theorem lengthHomogeneous_signed (b : Bool) {n : ℕ} {p : Poly R L}
    (hp : LengthHomogeneous n p) : LengthHomogeneous n (signedPoly b p) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨s,hs,rfl⟩
  exact hp s hs

theorem lengthHomogeneous_mul {n m : ℕ} {p q : Poly R L}
    (hp : LengthHomogeneous n p) (hq : LengthHomogeneous m q) :
    LengthHomogeneous (n+m) (mulPoly p q) := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨s,hs,ht⟩
  rcases List.mem_map.mp ht with ⟨v,hv,rfl⟩
  simp [List.length_append,hp s hs,hq v hv]

theorem dWord_lengthHomogeneous (parity : L → Bool) (delta : L → Poly R L)
    (hdelta : ∀ a, LengthHomogeneous 2 (delta a)) (w : List L) :
    LengthHomogeneous (w.length+1) (dWord parity delta w) := by
  induction w with
  | nil => exact lengthHomogeneous_nil _
  | cons a w ih =>
    apply lengthHomogeneous_add
    · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
        lengthHomogeneous_mul (hdelta a) (lengthHomogeneous_singleton (1:R) w)
    · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
        lengthHomogeneous_signed (parity a)
          (lengthHomogeneous_mul (lengthHomogeneous_singleton (1:R) [a]) ih)

theorem dPoly_lengthHomogeneous (parity : L → Bool) (delta : L → Poly R L)
    (hdelta : ∀ a, LengthHomogeneous 2 (delta a)) {n : ℕ} {p : Poly R L}
    (hp : LengthHomogeneous n p) : LengthHomogeneous (n+1) (dPoly parity delta p) := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨s,hs,ht⟩
  have h := lengthHomogeneous_scale s.scalar (dWord_lengthHomogeneous parity delta hdelta s.word)
  simpa [hp s hs] using h t ht

/-- Homogeneous elements of the actual standard free algebra, witnessed by finite word support. -/
def InDegree (n : ℕ) (x : FreeAlgebra R L) : Prop :=
  ∃ p : Poly R L, LengthHomogeneous n p ∧ tensorEquivFree R L (TensorQuotient.classOf p) = x

theorem inDegree_zero (n : ℕ) : InDegree n (0 : FreeAlgebra R L) :=
  ⟨[],lengthHomogeneous_nil n,toFree_classOf_nil⟩

theorem inDegree_gen (a : L) : InDegree 1 (FreeAlgebra.ι R a) := by
  refine ⟨KoszulSparseDerivation.singleton 1 [a],lengthHomogeneous_singleton 1 [a],?_⟩
  simp [KoszulSparseDerivation.singleton]

theorem inDegree_scalar (r : R) : InDegree 0 (algebraMap R (FreeAlgebra R L) r) := by
  refine ⟨KoszulSparseDerivation.singleton r [],lengthHomogeneous_singleton r [],?_⟩
  simp [KoszulSparseDerivation.singleton]

theorem inDegree_add {n : ℕ} {x y : FreeAlgebra R L}
    (hx : InDegree n x) (hy : InDegree n y) : InDegree n (x+y) := by
  rcases hx with ⟨p,hp,hx⟩; rcases hy with ⟨q,hq,hy⟩
  refine ⟨addPoly p q,lengthHomogeneous_add hp hq,?_⟩
  rw [TensorQuotient.classOf_add,map_add,hx,hy]

theorem inDegree_smul (r : R) {n : ℕ} {x : FreeAlgebra R L}
    (hx : InDegree n x) : InDegree n (r • x) := by
  rcases hx with ⟨p,hp,hx⟩
  refine ⟨scalePoly r p,lengthHomogeneous_scale r hp,?_⟩
  rw [classOf_scale,map_smul,hx]

theorem inDegree_mul {n m : ℕ} {x y : FreeAlgebra R L}
    (hx : InDegree n x) (hy : InDegree m y) : InDegree (n+m) (x*y) := by
  rcases hx with ⟨p,hp,hx⟩; rcases hy with ⟨q,hq,hy⟩
  refine ⟨mulPoly p q,lengthHomogeneous_mul hp hq,?_⟩
  rw [TensorQuotient.classOf_mul,map_mul,hx,hy]

def degreePiece (R L : Type) [CommRing R] [DecidableEq L] (n : ℕ) : Submodule R (FreeAlgebra R L) where
  carrier := InDegree n
  zero_mem' := inDegree_zero n
  add_mem' := inDegree_add
  smul_mem' := by intro r x hx; exact inDegree_smul r hx

theorem freeD_degree (parity : L → Bool) (delta : L → Poly R L)
    (hdelta : ∀ a, LengthHomogeneous 2 (delta a)) {n : ℕ} {x : FreeAlgebra R L}
    (hx : InDegree n x) : InDegree (n+1) (freeD parity delta x) := by
  rcases hx with ⟨p,hp,rfl⟩
  refine ⟨dPoly parity delta p,dPoly_lengthHomogeneous parity delta hdelta hp,?_⟩
  change _ = tensorEquivFree R L (TensorQuotient.quotientD parity delta
    ((tensorEquivFree R L).symm (tensorEquivFree R L (TensorQuotient.classOf p))))
  rw [AlgEquiv.symm_apply_apply,TensorQuotient.quotientD_classOf]

theorem delta1_quadratic (a : Fin 3) : LengthHomogeneous 2 (delta1 R a) := by
  intro t ht; fin_cases a
  · simp [delta1,KoszulSparseDerivation.singleton] at ht; subst t; rfl
  · simp [delta1,KoszulSparseDerivation.singleton] at ht; subst t; rfl
  · simp [delta1] at ht

theorem delta2_quadratic (a : Fin 3) : LengthHomogeneous 2 (delta2 R a) := by
  intro t ht; fin_cases a
  · simp [delta2,KoszulSparseDerivation.singleton] at ht; subst t; rfl
  · simp [delta2] at ht; rcases ht with rfl | rfl <;> rfl
  · simp [delta2] at ht

theorem d1_degree {n : ℕ} {x : PaperAlgebra R} (hx : InDegree n x) : InDegree (n+1) (d1 R x) :=
  freeD_degree allOdd (delta1 R) delta1_quadratic hx

theorem d2_degree {n : ℕ} {x : PaperAlgebra R} (hx : InDegree n x) : InDegree (n+1) (d2 R x) :=
  freeD_degree allOdd (delta2 R) delta2_quadratic hx

theorem signed_word_length (w : List L) (r : R) :
    signed (wordParity (fun _ : L => true) w) r = (-1:R)^w.length*r := by
  induction w with
  | nil => simp [wordParity,signed]
  | cons a w ih =>
    have hs : signed (Bool.xor true (wordParity (fun _ : L => true) w)) r =
        - signed (wordParity (fun _ : L => true) w) r := by
      cases wordParity (fun _ : L => true) w <;> simp [signed]
    change signed (Bool.xor true (wordParity (fun _ : L => true) w)) r = _
    rw [hs,ih,List.length_cons,pow_succ]
    ring

theorem twistPoly_lengthHomogeneous {n : ℕ} {p : Poly R L} (hp : LengthHomogeneous n p) :
    twistPoly (fun _ : L => true) p = scalePoly ((-1:R)^n) p := by
  apply List.map_congr_left
  intro t ht
  have h := signed_word_length t.word t.scalar
  rw [hp t ht] at h
  exact congrArg (fun r : R => (⟨r,t.word⟩ : Term R L)) h

theorem freeTwist_inDegree {n : ℕ} {x : FreeAlgebra R L} (hx : InDegree n x) :
    freeTwist (fun _ : L => true) x = (-1:R)^n • x := by
  rcases hx with ⟨p,hp,rfl⟩
  unfold freeTwist
  rw [AlgEquiv.symm_apply_apply,TensorQuotient.quotientTwist_classOf,
    twistPoly_lengthHomogeneous hp,classOf_scale,map_smul]

theorem freeD_graded_leibniz (delta : L → Poly R L) {n : ℕ} {x : FreeAlgebra R L}
    (hx : InDegree n x) (y : FreeAlgebra R L) :
    freeD (fun _ => true) delta (x*y) = freeD (fun _ => true) delta x*y +
      (-1:R)^n • (x*freeD (fun _ => true) delta y) := by
  rw [freeD_leibniz,freeTwist_inDegree hx,smul_mul_assoc]

theorem d1_graded_leibniz {n : ℕ} {x : PaperAlgebra R} (hx : InDegree n x) (y : PaperAlgebra R) :
    d1 R (x*y) = d1 R x*y + (-1:R)^n • (x*d1 R y) := freeD_graded_leibniz (delta1 R) hx y

theorem d2_graded_leibniz {n : ℕ} {x : PaperAlgebra R} (hx : InDegree n x) (y : PaperAlgebra R) :
    d2 R (x*y) = d2 R x*y + (-1:R)^n • (x*d2 R y) := freeD_graded_leibniz (delta2 R) hx y

end MaoLuDG
