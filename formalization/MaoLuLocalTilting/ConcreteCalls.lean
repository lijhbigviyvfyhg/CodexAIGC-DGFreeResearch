import MaoLuLocalTilting.TwoTermExample
import MaoLuLocalTilting.TruncatedNormalForm

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
open MaoLuExt MaoLuInvariants
noncomputable section
variable (R : Type) [CommRing R] [Nontrivial R]

def truncatedTwoTermMap (n : ℕ) (hn : 0<n) :
    twoTermComplex (Truncated R n) (root R n) ⟶
      (twoTermComplex (Truncated R n) (root R n))⟦(0:ℤ)-1⟧ :=
  socleExtremeMap _ twoTermRank (twoTermBasis (Truncated R n) (root R n))
    (Ideal.span ({root R n} : Set (Truncated R n)))
    (twoTerm_minimal _ _ _ (Ideal.subset_span (Set.mem_singleton _)))
    0 1 twoTermIndex0 twoTermIndex1 (truncatedSocle R n) (truncatedSocle_ann_rootIdeal R n hn)

theorem truncatedTwoTermMap_class_ne_zero (n : ℕ) (hn : 0<n) :
    (HomotopyCategory.quotient (ModuleCat (Truncated R n)) (ComplexShape.up ℤ)).map
      (truncatedTwoTermMap R n hn) ≠ 0 :=
  twoTerm_negative_class_ne_zero _ _ _ (Ideal.subset_span (Set.mem_singleton _))
    (truncatedSocle R n) (truncatedSocle_ne_zero R n hn) (truncatedSocle_ann_rootIdeal R n hn)

variable (S : Type) [CommRing S] [Nontrivial S]

def coordinateShiftedFreeIso (p : ℤ) :
    coordinateStalk S p ≅ ((CochainComplex.singleFunctor (ModuleCat S) 0).obj (ModuleCat.of S S))⟦-p⟧ :=
  minimalShiftedFreeIso (coordinateStalk S p) (coordinateStalkRank p) (coordinateStalkBasis S p)
    ⊥ (coordinateStalk_minimal S p ⊥) p p le_rfl (coordinateStalkIndex p) (coordinateStalkIndex p)
    (coordinateStalk_lower S p) (coordinateStalk_upper S p) 1 one_ne_zero
    (fun a ha => by simpa only [Ideal.mem_bot,one_mul] using ha)
    (coordinateStalk_noNegative S p) (coordinateStalk_commutativeEnd S p)

theorem coordinateFiniteNormalForm (p : ℤ) :
    ∃ q : ℤ, Nonempty (coordinateStalk S p ≅
      (single (ModuleCat S) (ComplexShape.up ℤ) q).obj (ModuleCat.of S S)) :=
  finite_minimal_stalk_normal_form _ (coordinateStalkRank p) (coordinateStalkBasis S p)
    (coordinateStalk_finite p) ⟨p,by simp [coordinateStalkRank]⟩
    ⊥ (coordinateStalk_minimal S p ⊥) 1 one_ne_zero
    (fun a ha => by simpa only [Ideal.mem_bot,one_mul] using ha)
    (coordinateStalk_noNegative S p) (coordinateStalk_commutativeEnd S p)

variable (k : Type) [Field k]

theorem coordinateTruncated3NormalForm (p : ℤ) :
    ∃ q : ℤ, Nonempty (coordinateStalk (Truncated k 3) p ≅
      (single (ModuleCat (Truncated k 3)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated k 3) (Truncated k 3))) :=
  truncated3_finite_minimal_normal_form k _ (coordinateStalkRank p) (coordinateStalkBasis _ p)
    (coordinateStalk_finite p) (coordinateStalk_not_isZero _ p) (coordinateStalk_minimal _ p _)
    (coordinateStalk_noNegative _ p) (coordinateStalk_commutativeEnd _ p)

theorem coordinateTruncated4NormalForm (p : ℤ) :
    ∃ q : ℤ, Nonempty (coordinateStalk (Truncated k 4) p ≅
      (single (ModuleCat (Truncated k 4)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated k 4) (Truncated k 4))) :=
  truncated4_finite_minimal_normal_form k _ (coordinateStalkRank p) (coordinateStalkBasis _ p)
    (coordinateStalk_finite p) (coordinateStalk_not_isZero _ p) (coordinateStalk_minimal _ p _)
    (coordinateStalk_noNegative _ p) (coordinateStalk_commutativeEnd _ p)

end
end MaoLuLocalTilting
