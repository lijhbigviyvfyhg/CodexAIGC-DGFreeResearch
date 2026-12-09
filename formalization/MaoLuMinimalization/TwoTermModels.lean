import MaoLuMinimalization.DerivedStalk
import MaoLuMinimalization.RemainderBasis

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module MaoLuLocalTilting
open MaoLuExt MaoLuInvariants
noncomputable section
variable (S : Type) [CommRing S]
local instance : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem twoTerm_finite_rank : Set.Finite (Function.support twoTermRank) := by
  apply (Set.toFinite ({0,1} : Set ℤ)).subset
  intro i hi
  by_contra he
  have hi' : i≠0 ∧ i≠1 := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] using he
  exact hi (by simp [twoTermRank,hi'.1,hi'.2])

theorem unitTwoTerm_entry (u : Sˣ) :
    basisCoordinate (twoTermBasis S (u:S) 1) twoTermIndex1
      ((twoTermComplex S (u:S)).d 0 1 (twoTermBasis S (u:S) 0 twoTermIndex0))=(u:S) := by
  simp [twoTermBasis,basisCoordinate,Pi.basisFun_equivFun,twoTermComplex,twoTermDifferential,
    Pi.basisFun_apply,Pi.single_apply,twoTermIndex0,twoTermIndex1]

def unitTwoTermCancellation (u : Sˣ) :=
  pivotCancellation (twoTermComplex S (u:S)) twoTermRank (twoTermBasis S (u:S))
    0 twoTermIndex0 twoTermIndex1 u (unitTwoTerm_entry S u)

def unitTwoTermReducedBasis (u : Sˣ) (i : ℤ) :=
  pivotRemainderBasis (twoTermComplex S (u:S)) twoTermRank (twoTermBasis S (u:S))
    0 twoTermIndex0 twoTermIndex1 u (unitTwoTerm_entry S u) i

theorem unitTwoTerm_boundary_eq_id (u : Sˣ) :
    elementaryBoundary (twoTermComplex S (u:S)) 0
      (pivotBackward (twoTermComplex S (u:S)) twoTermRank (twoTermBasis S (u:S))
        0 twoTermIndex0 twoTermIndex1 u)=𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i=0
  · subst i
    rw [elementaryBoundary_low]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext j
    have hj : j=twoTermIndex0 := by apply Fin.ext; have h := j.isLt; change j.val<1 at h; change j.val=0; omega
    cases hj
    simp [pivotBackward,twoTermBasis,basisCoordinate,Pi.basisFun_equivFun,twoTermComplex,
      twoTermDifferential,Pi.basisFun_apply,Pi.single_apply,twoTermIndex0,twoTermIndex1,smul_smul]
  · by_cases hi' : i=1
    · subst i
      have hh : (elementaryBoundary (twoTermComplex S (u:S)) 0
          (pivotBackward (twoTermComplex S (u:S)) twoTermRank (twoTermBasis S (u:S))
            0 twoTermIndex0 twoTermIndex1 u)).f 1=
          pivotBackward (twoTermComplex S (u:S)) twoTermRank (twoTermBasis S (u:S))
            0 twoTermIndex0 twoTermIndex1 u ≫ (twoTermComplex S (u:S)).d 0 1 :=
        elementaryBoundary_high _ 0 _
      apply hh.trans
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      funext j
      have hj : j=twoTermIndex1 := by apply Fin.ext; have h := j.isLt; change j.val<1 at h; change j.val=0; omega
      cases hj
      simp [pivotBackward,twoTermBasis,basisCoordinate,Pi.basisFun_equivFun,twoTermComplex,
        twoTermDifferential,Pi.basisFun_apply,Pi.single_apply,twoTermIndex0,twoTermIndex1,smul_smul]
    · exact (twoTerm_isZero_off S (u:S) i hi hi').eq_of_src _ _

def unitTwoTerm_contraction (u : Sˣ) : Homotopy (𝟙 (twoTermComplex S (u:S))) 0 := by
  have h := elementaryNullHomotopy (twoTermComplex S (u:S)) 0
    (pivotBackward (twoTermComplex S (u:S)) twoTermRank (twoTermBasis S (u:S))
      0 twoTermIndex0 twoTermIndex1 u)
  simpa only [unitTwoTerm_boundary_eq_id] using h

theorem unitTwoTerm_derived_isZero (u : Sˣ) :
    IsZero ((DerivedCategory.Q (C := ModuleCat S)).obj (twoTermComplex S (u:S))) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  have h := HomologicalComplexUpToQuasiIso.Q_map_eq_of_homotopy (unitTwoTerm_contraction S u)
  change (DerivedCategory.Q (C := ModuleCat S)).map (𝟙 _)=(DerivedCategory.Q (C := ModuleCat S)).map 0 at h
  exact ((DerivedCategory.Q (C := ModuleCat S)).map_id _).symm.trans
    (h.trans (Functor.map_zero (DerivedCategory.Q (C := ModuleCat S)) _ _))

theorem unitTwoTerm_not_minimal (I : Ideal S) (hI : I≠⊤) (u : Sˣ) :
    ¬IsMinimalOverIdeal (twoTermComplex S (u:S)) twoTermRank (twoTermBasis S (u:S)) I := by
  intro hmin
  have hx := hmin 0 1 (twoTermBasis S (u:S) 0 twoTermIndex0) twoTermIndex1
  rw [unitTwoTerm_entry S u] at hx
  exact hI (I.eq_top_of_isUnit_mem hx u.isUnit)

end
end MaoLuMinimalization
