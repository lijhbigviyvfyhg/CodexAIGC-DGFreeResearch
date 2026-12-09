import MaoLuExt.ZeroEnd
import Mathlib.RingTheory.AdjoinRoot

namespace MaoLuExt
open MaoLuDG MaoLuResolution Polynomial Module
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] {D : DGData R} {n : ℕ}

/-- The quotient is mathlib's actual `R[X] / (X^n)`. -/
abbrev Truncated (R : Type) [CommRing R] (n : ℕ) := AdjoinRoot ((X : R[X])^n)

def truncatedBasis (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) : Basis (Fin n) R (Truncated R n) :=
  (AdjoinRoot.powerBasis' (monic_X_pow n : ((X : R[X])^n).Monic)).basis.reindex
    (finCongr (by simp))

theorem truncatedBasis_apply (j : Fin n) :
    truncatedBasis R n j=(AdjoinRoot.root ((X : R[X])^n))^j.val := by
  simp only [truncatedBasis,Basis.reindex_apply]
  exact (AdjoinRoot.powerBasis' (monic_X_pow n)).basis_eq_pow _

theorem aug_shift_pow (hn : 0<n) (k : ℕ) (j : Fin n) :
    augF (⟨0,hn⟩ : Fin n) (((shift R n)^k) (Pi.single j 1)) = if j.val=k then 1 else 0 := by
  change augmentation R (((shift R n)^k) (Pi.single j 1) ⟨0,hn⟩)=_
  rw [shift_pow]
  split_ifs <;> simp_all [Pi.single_apply,Fin.ext_iff] <;> omega

def polynomialEndMap (S : FiniteSemiFree D n) (t : zeroEnd S) (ht : t^n=0) :
    Truncated R n →ₐ[R] zeroEnd S :=
  Ideal.Quotient.liftₐ (Ideal.span {((X : R[X])^n)}) (aeval t) (by
    intro p hp
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hp
    rw [hu,map_mul]
    simp [ht])

@[simp] theorem polynomialEndMap_root (S : FiniteSemiFree D n) (t : zeroEnd S) (ht : t^n=0) :
    polynomialEndMap S t ht (AdjoinRoot.root ((X : R[X])^n))=t := by
  change (aeval t) X=t
  simp

theorem polynomialEndMap_bijective (S : FiniteSemiFree D n) (i : Fin n)
    (hz : ∀ v, VectorDegree 0 v → S.delta v=0 → v=scalarVector i (augF i v))
    (t : zeroEnd S) (ht : t^n=0)
    (he : ∀ (k j : Fin n), endAugmentation S i (t^k.val) j=if j=k then 1 else 0) :
    Function.Bijective (polynomialEndMap S t ht) := by
  let b := truncatedBasis R n
  let φ := polynomialEndMap S t ht
  have hcomp : (endAugmentation S i).comp φ.toLinearMap=b.equivFun.toLinearMap := by
    apply b.ext
    intro k
    apply _root_.funext
    intro j
    change endAugmentation S i (φ (truncatedBasis R n k)) j=(b.equivFun (b k)) j
    rw [show (b.equivFun (b k)) j=(if j=k then 1 else 0) by simp [eq_comm]]
    rw [truncatedBasis_apply,map_pow]
    change endAugmentation S i ((polynomialEndMap S t ht (AdjoinRoot.root ((X:R[X])^n)))^k.val) j=_
    rw [polynomialEndMap_root,he]
  have heq (x : Truncated R n) : endAugmentation S i (φ x)=b.equivFun x :=
    DFunLike.congr_fun hcomp x
  constructor
  · intro x y h
    apply b.equivFun.injective
    rw [← heq,← heq,h]
  · intro f
    obtain ⟨x,hx⟩ := b.equivFun.surjective (endAugmentation S i f)
    refine ⟨x,endAugmentation_injective S i hz ?_⟩
    exact (heq x).trans hx

def zeroEndPresentation1 (R : Type) [CommRing R] [Nontrivial R] :
    Truncated R 3 ≃ₐ[R] zeroEnd (semiFree1 R) :=
  AlgEquiv.ofBijective (polynomialEndMap (semiFree1 R) (shift1 R) shift1_cube)
    (polynomialEndMap_bijective (semiFree1 R) 0 zero_cycles1 (shift1 R) shift1_cube (by
      intro k j
      change augF 0 (((shift R 3)^k.val) (Pi.single j 1))=_
      simpa only [Fin.ext_iff] using aug_shift_pow (R:=R) (by decide : 0<3) k.val j))

def zeroEndPresentation2 (R : Type) [CommRing R] [Nontrivial R] :
    Truncated R 4 ≃ₐ[R] zeroEnd (semiFree2 R) :=
  AlgEquiv.ofBijective (polynomialEndMap (semiFree2 R) (shift2 R) shift2_fourth)
    (polynomialEndMap_bijective (semiFree2 R) 0 zero_cycles2 (shift2 R) shift2_fourth (by
      intro k j
      change augF 0 (((shift R 4)^k.val) (Pi.single j 1))=_
      simpa only [Fin.ext_iff] using aug_shift_pow (R:=R) (by decide : 0<4) k.val j))

end
end MaoLuExt
