import MaoLuKoszulDual.ClosedEnd

namespace MaoLuKoszulDual
open CategoryTheory DGAlgebra MaoLuExt MaoLuDG MaoLuResolution
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] {D : DGData R} {n : ℕ}

theorem endAugmentation_polynomial (S : FiniteSemiFree D n) (i : Fin n)
    (t : zeroEnd S) (ht : t^n=0)
    (he : ∀ (k j : Fin n),endAugmentation S i (t^k.val) j=if j=k then 1 else 0) :
    (endAugmentation S i).comp (polynomialEndMap S t ht).toLinearMap=
      (truncatedBasis R n).equivFun.toLinearMap := by
  apply (truncatedBasis R n).ext
  intro k
  funext j
  change endAugmentation S i (polynomialEndMap S t ht (truncatedBasis R n k)) j=
    ((truncatedBasis R n).equivFun (truncatedBasis R n k)) j
  rw [show ((truncatedBasis R n).equivFun (truncatedBasis R n k)) j=(if j=k then 1 else 0) by simp [eq_comm]]
  rw [truncatedBasis_apply,map_pow,polynomialEndMap_root,he]

theorem endAugmentation_surjective (S : FiniteSemiFree D n) (i : Fin n)
    (t : zeroEnd S) (ht : t^n=0)
    (he : ∀ (k j : Fin n),endAugmentation S i (t^k.val) j=if j=k then 1 else 0) :
    Function.Surjective (endAugmentation S i) := by
  intro w
  let x := (truncatedBasis R n).equivFun.symm w
  refine ⟨polynomialEndMap S t ht x,?_⟩
  have h := LinearMap.congr_fun (endAugmentation_polynomial S i t ht he) x
  exact h.trans ((truncatedBasis R n).equivFun.apply_symm_apply w)

theorem endAugmentation_bijective1 (R : Type) [CommRing R] [Nontrivial R] :
    Function.Bijective (endAugmentation (semiFree1 R) 0) :=
  ⟨endAugmentation_injective _ _ zero_cycles1,
    endAugmentation_surjective _ _ (shift1 R) shift1_cube (by
      intro k j
      change augF 0 (((shift R 3)^k.val) (Pi.single j 1))=if j=k then 1 else 0
      simpa only [Fin.ext_iff] using aug_shift_pow (R:=R) (by decide : 0<3) k.val j)⟩

theorem endAugmentation_bijective2 (R : Type) [CommRing R] [Nontrivial R] :
    Function.Bijective (endAugmentation (semiFree2 R) 0) :=
  ⟨endAugmentation_injective _ _ zero_cycles2,
    endAugmentation_surjective _ _ (shift2 R) shift2_fourth (by
      intro k j
      change augF 0 (((shift R 4)^k.val) (Pi.single j 1))=if j=k then 1 else 0
      simpa only [Fin.ext_iff] using aug_shift_pow (R:=R) (by decide : 0<4) k.val j)⟩

end
end MaoLuKoszulDual
