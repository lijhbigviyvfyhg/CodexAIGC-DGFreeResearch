import DGAlgebra.ModuleKResolving

/-! The K-injective and K-projective DG modules form triangulated subcategories. -/

universe u

open CategoryTheory Limits
open CategoryTheory.Pretriangulated
open scoped ZeroObject

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

instance homotopyKInjective_isoClosed :
    (homotopyKInjective A).IsClosedUnderIsomorphisms where
  of_iso e hI N hN := by
    constructor
    intro f g
    apply (cancel_mono e.inv).1
    exact (hI N hN).elim _ _

instance homotopyKProjective_isoClosed :
    (homotopyKProjective A).IsClosedUnderIsomorphisms where
  of_iso e hP N hN := by
    constructor
    intro f g
    apply (cancel_epi e.hom).1
    exact (hP N hN).elim _ _

instance homotopyKInjective_shift : (homotopyKInjective A).IsStableUnderShift ℤ :=
  ⟨fun n => ⟨by
    intro I hI N hN
    haveI : Subsingleton (N⟦-n⟧ ⟶ I) := hI _ ((moduleAcyclic A).le_shift (-n) _ hN)
    let e : (N⟦-n⟧ ⟶ I) ≃ (N ⟶ I⟦n⟧) :=
      (shiftEquiv' (ModuleHomotopyCategory A) (-n) n (neg_add_cancel n)).toAdjunction.homEquiv
        N I
    exact e.symm.subsingleton⟩⟩

instance homotopyKProjective_shift : (homotopyKProjective A).IsStableUnderShift ℤ :=
  ⟨fun n => ⟨by
    intro P hP N hN
    haveI : Subsingleton (P ⟶ N⟦-n⟧) := hP _ ((moduleAcyclic A).le_shift (-n) _ hN)
    let e : (P⟦n⟧ ⟶ N) ≃ (P ⟶ N⟦-n⟧) :=
      (shiftEquiv' (ModuleHomotopyCategory A) n (-n) (add_neg_cancel n)).toAdjunction.homEquiv
        P N
    exact e.subsingleton⟩⟩

instance homotopyKInjective_triangulated : (homotopyKInjective A).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun _ _ => inferInstance⟩
  toIsStableUnderShift := homotopyKInjective_shift A
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' (by
    intro T hT h₁ h₃ N hN
    apply subsingleton_of_forall_eq 0
    intro f
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT f ((h₃ N hN).elim _ _)
    rw [hg, (h₁ N hN).elim g 0, zero_comp])

instance homotopyKProjective_triangulated : (homotopyKProjective A).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun _ _ => inferInstance⟩
  toIsStableUnderShift := homotopyKProjective_shift A
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' (by
    intro T hT h₁ h₃ N hN
    apply subsingleton_of_forall_eq 0
    intro f
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f ((h₁ N hN).elim _ _)
    rw [hg, (h₃ N hN).elim g 0, comp_zero])

theorem isKInjective_shift (I : LeftModule A) (hI : IsKInjective I) (n : ℤ) :
    IsKInjective (shiftModule I n) := by
  apply (isKInjective_iff _).2
  exact (homotopyKInjective A).prop_of_iso
    (((toModuleHomotopy A).commShiftIso n).symm.app I)
    ((homotopyKInjective A).le_shift n _ ((isKInjective_iff I).1 hI))

theorem isKProjective_shift (P : LeftModule A) (hP : IsKProjective P) (n : ℤ) :
    IsKProjective (shiftModule P n) := by
  apply (isKProjective_iff _).2
  exact (homotopyKProjective A).prop_of_iso
    (((toModuleHomotopy A).commShiftIso n).symm.app P)
    ((homotopyKProjective A).le_shift n _ ((isKProjective_iff P).1 hP))

end DGAlgebra
