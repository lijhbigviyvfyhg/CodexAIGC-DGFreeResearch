import MaoLuDG.Differential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace MaoLuDG
open CodexAIGC

variable {R : Type} [CommRing R]

def allOdd : Fin 3 → Bool := fun _ => true

def delta1 (R : Type) [CommRing R] (i : Fin 3) : KoszulSparseDerivation.Poly R (Fin 3) :=
  if i = 0 then KoszulSparseDerivation.singleton 1 [2,2]
  else if i = 1 then KoszulSparseDerivation.singleton 1 [1,1] else []

def delta2 (R : Type) [CommRing R] (i : Fin 3) : KoszulSparseDerivation.Poly R (Fin 3) :=
  if i = 0 then KoszulSparseDerivation.singleton 1 [2,2]
  else if i = 1 then [⟨1,[0,2]⟩,⟨1,[2,0]⟩] else []

theorem delta1_odd : KoszulSparseDerivation.OddGeneratorMap allOdd (delta1 R) := by
  intro a t h
  fin_cases a
  · simp [delta1,KoszulSparseDerivation.singleton] at h
    subst t; rfl
  · simp [delta1,KoszulSparseDerivation.singleton] at h
    subst t; rfl
  · simp [delta1] at h

theorem delta2_odd : KoszulSparseDerivation.OddGeneratorMap allOdd (delta2 R) := by
  intro a t h
  fin_cases a
  · simp [delta2,KoszulSparseDerivation.singleton] at h
    subst t; rfl
  · simp [delta2] at h
    rcases h with rfl | rfl <;> rfl
  · simp [delta2] at h

theorem delta1_square_zero : KoszulSparseDerivation.SquareZeroOnGenerators allOdd (delta1 R) := by
  intro a w
  fin_cases a <;>
    simp [delta1,allOdd,KoszulSparseDerivation.dPoly,KoszulSparseDerivation.dWord,
      KoszulSparseDerivation.singleton,KoszulSparseDerivation.scalePoly,
      KoszulSparseDerivation.mulPoly,KoszulSparseDerivation.addPoly,
      KoszulSparseDerivation.signedPoly,KoszulSparseDerivation.coeff]
  all_goals split_ifs <;> simp_all

theorem delta2_square_zero : KoszulSparseDerivation.SquareZeroOnGenerators allOdd (delta2 R) := by
  intro a w
  fin_cases a <;>
    simp [delta2,allOdd,KoszulSparseDerivation.dPoly,KoszulSparseDerivation.dWord,
      KoszulSparseDerivation.singleton,KoszulSparseDerivation.scalePoly,
      KoszulSparseDerivation.mulPoly,KoszulSparseDerivation.addPoly,
      KoszulSparseDerivation.signedPoly,KoszulSparseDerivation.coeff]
  all_goals split_ifs <;> simp_all

abbrev PaperAlgebra (R : Type) [CommRing R] := FreeAlgebra R (Fin 3)
def gen (R : Type) [CommRing R] (i : Fin 3) : PaperAlgebra R := FreeAlgebra.ι R i

def d1 (R : Type) [CommRing R] : PaperAlgebra R →ₗ[R] PaperAlgebra R := freeD allOdd (delta1 R)
def d2 (R : Type) [CommRing R] : PaperAlgebra R →ₗ[R] PaperAlgebra R := freeD allOdd (delta2 R)

theorem d1_square_zero (x : PaperAlgebra R) : d1 R (d1 R x) = 0 :=
  freeD_square_zero allOdd (delta1 R) delta1_odd delta1_square_zero x

theorem d2_square_zero (x : PaperAlgebra R) : d2 R (d2 R x) = 0 :=
  freeD_square_zero allOdd (delta2 R) delta2_odd delta2_square_zero x

@[simp] theorem toFree_scalar {L : Type} [DecidableEq L] (r : R) :
    tensorEquivFree R L (TensorQuotient.scalar r) = algebraMap R (FreeAlgebra R L) r :=
  (tensorEquivFree R L).commutes r

@[simp] theorem toFree_wordClass {L : Type} [DecidableEq L] (w : List L) :
    tensorEquivFree R L (TensorQuotient.wordClass w) = (w.map (FreeAlgebra.ι R)).prod := by
  induction w with
  | nil => simp [TensorQuotient.wordClass]
  | cons a w ih => simp [TensorQuotient.wordClass,ih]

@[simp] theorem toFree_classOf_nil {L : Type} [DecidableEq L] :
    tensorEquivFree R L (TensorQuotient.classOf ([] : KoszulSparseDerivation.Poly R L)) = 0 :=
  map_zero _

@[simp] theorem toFree_classOf_cons {L : Type} [DecidableEq L]
    (t : KoszulSparseDerivation.Term R L) (p : KoszulSparseDerivation.Poly R L) :
    tensorEquivFree R L (TensorQuotient.classOf (t::p)) =
      algebraMap R (FreeAlgebra R L) t.scalar * (t.word.map (FreeAlgebra.ι R)).prod +
      tensorEquivFree R L (TensorQuotient.classOf p) := by
  rw [TensorQuotient.classOf_cons,map_add,map_mul,toFree_scalar,toFree_wordClass]

@[simp] theorem d1_gen0 : d1 R (gen R 0) = gen R 2 * gen R 2 := by
  change freeD allOdd (delta1 R) (FreeAlgebra.ι R 0) = _
  rw [freeD_generator]
  simp [delta1,KoszulSparseDerivation.singleton,gen]

@[simp] theorem d1_gen1 : d1 R (gen R 1) = gen R 1 * gen R 1 := by
  change freeD allOdd (delta1 R) (FreeAlgebra.ι R 1) = _
  rw [freeD_generator]
  simp [delta1,KoszulSparseDerivation.singleton,gen]

@[simp] theorem d1_gen2 : d1 R (gen R 2) = 0 := by
  change freeD allOdd (delta1 R) (FreeAlgebra.ι R 2) = _
  rw [freeD_generator]
  simp [delta1]

@[simp] theorem d2_gen0 : d2 R (gen R 0) = gen R 2 * gen R 2 := by
  change freeD allOdd (delta2 R) (FreeAlgebra.ι R 0) = _
  rw [freeD_generator]
  simp [delta2,KoszulSparseDerivation.singleton,gen]

@[simp] theorem d2_gen1 : d2 R (gen R 1) = gen R 0 * gen R 2 + gen R 2 * gen R 0 := by
  change freeD allOdd (delta2 R) (FreeAlgebra.ι R 1) = _
  rw [freeD_generator]
  simp [delta2,gen]

@[simp] theorem d2_gen2 : d2 R (gen R 2) = 0 := by
  change freeD allOdd (delta2 R) (FreeAlgebra.ι R 2) = _
  rw [freeD_generator]
  simp [delta2]

end MaoLuDG
