import MaoLuExactModels.DerivedOrdinaryShift
import MaoLuExactModels.SelfHomTransport

namespace MaoLuExactModels
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local instance ordinaryConditionsDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem ordinaryDerived_noNegative_iff (X : Derived (constantAlgebra (R := R) S)) :
    NoNegativeSelfHom (ordinaryDerivedEquivalence.functor.obj X) ↔ NoNegativeSelfHom X :=
  ⟨noNegativeSelfHom_reflect _ X,noNegativeSelfHom_map_equivalence _ X⟩

theorem ordinaryDerived_commutativeEnd_iff (X : Derived (constantAlgebra (R := R) S)) :
    CommutativeEnd (ordinaryDerivedEquivalence.functor.obj X) ↔ CommutativeEnd X :=
  ⟨commutativeEnd_reflect _ X,commutativeEnd_map_equivalence _ X⟩

theorem ordinaryDerived_preserves_compact (X : Derived (constantAlgebra (R := R) S))
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    MaoLuCompact.IsCompact.{1,1,0} (ordinaryDerivedEquivalence.functor.obj X) :=
  MaoLuTiltingAction.compact_map_equivalence ordinaryDerivedEquivalence hX

theorem ordinaryDerived_reflects_compact (X : Derived (constantAlgebra (R := R) S))
    (hX : MaoLuCompact.IsCompact.{1,1,0} (ordinaryDerivedEquivalence.functor.obj X)) :
    MaoLuCompact.IsCompact.{1,1,0} X := by
  let E : Derived (constantAlgebra (R := R) S) ≌ DerivedCategory (ModuleCat S) :=
    ordinaryDerivedEquivalence
  letI : E.symm.functor.Additive := ordinaryDerivedInverse_additive (R := R) (S := S)
  have h : MaoLuCompact.IsCompact.{1,1,0} (E.inverse.obj (E.functor.obj X)) :=
    MaoLuTiltingAction.compact_map_equivalence E.symm hX
  exact MaoLuCompact.isCompact_of_iso (E.unitIso.app X).symm h

theorem ordinaryDerived_compact_iff (X : Derived (constantAlgebra (R := R) S)) :
    MaoLuCompact.IsCompact.{1,1,0} (ordinaryDerivedEquivalence.functor.obj X) ↔
      MaoLuCompact.IsCompact.{1,1,0} X :=
  ⟨ordinaryDerived_reflects_compact X,ordinaryDerived_preserves_compact X⟩

theorem cochain_noNegative_iff (K : CochainComplex (ModuleCat.{0} S) ℤ) :
    NoNegativeSelfHom ((DerivedCategory.Q (C := ModuleCat S)).obj K) ↔
      MaoLuMinimalization.HasNoNegativeDerivedSelfHom K := by
  constructor
  · intro h n hn
    exact ⟨fun f g => (cancel_mono (((DerivedCategory.Q (C := ModuleCat S)).commShiftIso n).hom.app K)).mp
      ((h n hn).elim _ _)⟩
  · intro h n hn
    exact ⟨fun f g => (cancel_mono (((DerivedCategory.Q (C := ModuleCat S)).commShiftIso n).inv.app K)).mp
      ((h n hn).elim _ _)⟩

theorem cochain_commutativeEnd_iff (K : CochainComplex (ModuleCat.{0} S) ℤ) :
    CommutativeEnd ((DerivedCategory.Q (C := ModuleCat S)).obj K) ↔
      MaoLuMinimalization.HasCommutativeDerivedEnd K := Iff.rfl

end
end MaoLuExactModels
