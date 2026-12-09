import MaoLuMinimalization.TwoTermModels

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module MaoLuLocalTilting
open MaoLuExt MaoLuInvariants
noncomputable section
local instance (T : Type) [CommRing T] : HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _
variable (R : Type) [CommRing R] [Nontrivial R]

theorem truncatedTwoTerm_derivedMap_ne_zero (n : ℕ) (hn : 0<n) :
    (DerivedCategory.Q (C := ModuleCat (Truncated R n))).map (truncatedTwoTermMap R n hn)≠0 :=
  socleExtremeMap_derivedClass_ne_zero _ _ _ _
    (twoTerm_minimal _ _ _ (Ideal.subset_span (Set.mem_singleton _)))
    0 1 twoTermIndex0 twoTermIndex1
    (fun i hi => twoTerm_isZero_off _ _ i (by omega) (by omega))
    (fun i hi => twoTerm_isZero_off _ _ i (by omega) (by omega))
    (truncatedSocle R n) (truncatedSocle_ne_zero R n hn) (truncatedSocle_ann_rootIdeal R n hn)

variable (S : Type) [CommRing S] [Nontrivial S]

def coordinateDerivedStalkIso (p : ℤ) :
    coordinateStalk S p ≅ (single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S) :=
  minimalDerivedStalkIso _ (coordinateStalkRank p) (coordinateStalkBasis S p)
    ⊥ (coordinateStalk_minimal S p ⊥) p p le_rfl (coordinateStalkIndex p) (coordinateStalkIndex p)
    (coordinateStalk_lower S p) (coordinateStalk_upper S p) 1 one_ne_zero
    (fun a ha => by simpa only [Ideal.mem_bot,one_mul] using ha)
    (coordinateStalk_noNegativeDerived p) (coordinateStalk_commutativeDerivedEnd p)

variable (k : Type) [Field k]

theorem coordinateTruncated3DerivedNormalForm (p : ℤ) :
    ∃ q : ℤ, Nonempty
      ((DerivedCategory.Q (C := ModuleCat (Truncated k 3))).obj (coordinateStalk (Truncated k 3) p) ≅
        (DerivedCategory.Q (C := ModuleCat (Truncated k 3))).obj
          ((single (ModuleCat (Truncated k 3)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated k 3) (Truncated k 3)))) :=
  truncated3_finite_free_derived_normal_form k _ (coordinateStalkRank p) (coordinateStalkBasis _ p)
    (coordinateStalk_finite p) (coordinateStalk_derived_not_isZero p)
    (coordinateStalk_noNegativeDerived p) (coordinateStalk_commutativeDerivedEnd p)

theorem coordinateTruncated4DerivedNormalForm (p : ℤ) :
    ∃ q : ℤ, Nonempty
      ((DerivedCategory.Q (C := ModuleCat (Truncated k 4))).obj (coordinateStalk (Truncated k 4) p) ≅
        (DerivedCategory.Q (C := ModuleCat (Truncated k 4))).obj
          ((single (ModuleCat (Truncated k 4)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated k 4) (Truncated k 4)))) :=
  truncated4_finite_free_derived_normal_form k _ (coordinateStalkRank p) (coordinateStalkBasis _ p)
    (coordinateStalk_finite p) (coordinateStalk_derived_not_isZero p)
    (coordinateStalk_noNegativeDerived p) (coordinateStalk_commutativeDerivedEnd p)

theorem truncated3UnitMinimalModel :
    ∃ (L : CochainComplex (ModuleCat (Truncated k 3)) ℤ) (r : ℤ→ℕ)
      (a : ∀ i : ℤ, Basis (Fin (r i)) (Truncated k 3) (L.X i)),
      Set.Finite (Function.support r) ∧ IsMinimalOverIdeal L r a (RingHom.ker (constant3 (k := k)).toRingHom) ∧
        Nonempty (HomotopyEquiv (twoTermComplex (Truncated k 3) 1) L) :=
  truncated3_finite_minimal_model k _ twoTermRank (twoTermBasis _ _) twoTerm_finite_rank

theorem truncated4UnitMinimalModel :
    ∃ (L : CochainComplex (ModuleCat (Truncated k 4)) ℤ) (r : ℤ→ℕ)
      (a : ∀ i : ℤ, Basis (Fin (r i)) (Truncated k 4) (L.X i)),
      Set.Finite (Function.support r) ∧ IsMinimalOverIdeal L r a (RingHom.ker (constant4 (k := k)).toRingHom) ∧
        Nonempty (HomotopyEquiv (twoTermComplex (Truncated k 4) 1) L) :=
  truncated4_finite_minimal_model k _ twoTermRank (twoTermBasis _ _) twoTerm_finite_rank

end
end MaoLuMinimalization
