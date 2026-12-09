import MaoLuFreeDiagonal

namespace MaoLuA1Diagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuFreeDiagonal
noncomputable section
variable {R : Type} [CommRing R]

theorem zDegree_head (g : Fin 3) (q : ℤ) (x : zAlgPiece R q) :
    ZDegree (q-1) (head g x.val) := by
  refine homogeneous_word_induction q (fun x => ZDegree (q-1) (head g x.val)) ?_ ?_ ?_ ?_ x
  · change ZDegree (q-1) (head g (0 : A R))
    rw [map_zero]
    exact zDegree_zero _
  · intro w h
    change ZDegree (q-1) (head g (word R w))
    rw [head_word]
    cases w with
    | nil => exact zDegree_zero _
    | cons i w =>
      simp only [headWeight]
      split_ifs
      · have hq : q-1=(w.length:ℤ) := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at h; omega
        rw [hq]
        exact (zDegree_nat w.length _).2 (inDegree_word w)
      · exact zDegree_zero _
  · intro a b ha hb
    change ZDegree (q-1) (head g (a.val+b.val))
    rw [map_add]
    exact zDegree_add ha hb
  · intro r a ha
    change ZDegree (q-1) (head g (r • a.val))
    rw [map_smul]
    exact zDegree_smul r ha

def homogeneousHead (g : Fin 3) (q : ℤ) : zAlgPiece R q →ₗ[R] zAlgPiece R (q-1) where
  toFun x := ⟨head g x.val,zDegree_head g q x⟩
  map_add' a b := Subtype.ext (map_add _ _ _)
  map_smul' r a := Subtype.ext ((head g).map_smul r a.val)

@[simp] theorem homogeneousHead_val (g : Fin 3) (q : ℤ) (x : zAlgPiece R q) :
    (homogeneousHead g q x).val=head g x.val := rfl

end
end MaoLuA1Diagonal
