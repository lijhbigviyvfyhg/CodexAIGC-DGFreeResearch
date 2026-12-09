import MaoLuDG.WordLinear
import Mathlib.RingTheory.GradedAlgebra.Basic

namespace MaoLuDG
open scoped DirectSum
set_option synthInstance.maxHeartbeats 200000
noncomputable section
variable {R L : Type} [CommRing R] [DecidableEq L]

def wordDecompose (R L : Type) [CommRing R] [DecidableEq L] :
    FreeAlgebra R L →ₗ[R] ⨁ n : ℕ, degreePiece R L n :=
  wordLinear (fun w => DirectSum.lof R ℕ (fun n => degreePiece R L n) w.length
    ⟨word R w,inDegree_word w⟩)

theorem wordDecompose_inDegree {n : ℕ} {x : FreeAlgebra R L} (hx : InDegree n x) :
    wordDecompose R L x = DirectSum.lof R ℕ (fun n => degreePiece R L n) n ⟨x,hx⟩ := by
  let f := wordDecompose R L
  have h : ∃ hx : InDegree n x,
      f x = DirectSum.lof R ℕ (fun n => degreePiece R L n) n ⟨x,hx⟩ := by
    refine inDegree_induction (P:=fun x => ∃ hx : InDegree n x,
      f x = DirectSum.lof R ℕ (fun n => degreePiece R L n) n ⟨x,hx⟩) ?_ ?_ ?_ ?_ hx
    · refine ⟨inDegree_zero n,?_⟩
      change f 0 = DirectSum.lof R ℕ (fun n => degreePiece R L n) n 0
      simp
    · intro w hw
      subst n
      refine ⟨inDegree_word w,?_⟩
      exact wordLinear_word _ _
    · intro x y hx hy
      rcases hx with ⟨hx,hfx⟩
      rcases hy with ⟨hy,hfy⟩
      refine ⟨inDegree_add hx hy,?_⟩
      rw [map_add,hfx,hfy,← map_add]
      rfl
    · intro r x hx
      rcases hx with ⟨hx,hfx⟩
      refine ⟨inDegree_smul r hx,?_⟩
      rw [map_smul,hfx,← map_smul]
      rfl
  exact h.choose_spec

theorem wordDecompose_left_inv :
    (DirectSum.coeLinearMap (degreePiece R L)).comp (wordDecompose R L) =
      LinearMap.id := by
  apply linear_word_ext
  intro w
  change DirectSum.coeLinearMap (degreePiece R L) (wordDecompose R L (word R w)) = word R w
  rw [wordDecompose_inDegree (inDegree_word w)]
  exact DirectSum.coeLinearMap_of _ _ _

theorem wordDecompose_right_inv :
    (wordDecompose R L).comp (DirectSum.coeLinearMap (degreePiece R L)) =
      LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  change wordDecompose R L (DirectSum.coeLinearMap (degreePiece R L)
    (DirectSum.of (fun n => degreePiece R L n) n x)) = _
  rw [DirectSum.coeLinearMap_of,wordDecompose_inDegree x.property]
  rfl

instance degreePieceGradedMonoid (R L : Type) [CommRing R] [DecidableEq L] :
    SetLike.GradedMonoid (degreePiece R L) where
  one_mem := by simpa using (inDegree_scalar (R:=R) (L:=L) 1)
  mul_mem _ _ _ _ hx hy := inDegree_mul hx hy

instance degreePieceDecomposition (R L : Type) [CommRing R] [DecidableEq L] :
    DirectSum.Decomposition (degreePiece R L) :=
  DirectSum.Decomposition.ofLinearMap (degreePiece R L) (wordDecompose R L)
    wordDecompose_left_inv wordDecompose_right_inv

theorem degreePiece_isInternal (R L : Type) [CommRing R] [DecidableEq L] :
    DirectSum.IsInternal (degreePiece R L) := DirectSum.Decomposition.isInternal _

instance degreePieceGradedAlgebra (R L : Type) [CommRing R] [DecidableEq L] :
    GradedAlgebra (degreePiece R L) where
  __ := (inferInstance : SetLike.GradedMonoid (degreePiece R L))
  __ := degreePieceDecomposition R L

def standardGradingEquiv (R L : Type) [CommRing R] [DecidableEq L] :
    (⨁ n : ℕ, degreePiece R L n) ≃ₐ[R] FreeAlgebra R L :=
  (degreePiece_isInternal R L).coeAlgEquiv

end
end MaoLuDG
