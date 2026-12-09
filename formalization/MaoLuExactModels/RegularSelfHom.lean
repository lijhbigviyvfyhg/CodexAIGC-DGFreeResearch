import MaoLuExactModels.RegularOrdinary

namespace MaoLuExactModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local instance regularSelfHomDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem regularDerived_noNegative : NoNegativeSelfHom
    ((toDerived (constantAlgebra (R := R) S)).obj (regularModule (constantAlgebra S))) := by
  apply noNegativeSelfHom_reflect ordinaryDerivedEquivalence.functor
  exact noNegativeSelfHom_of_iso (ordinaryDerivedEquivalenceFactors.app _).symm
    ((cochain_noNegative_iff _).mpr
      (MaoLuMinimalization.supportedAt_hasNoNegativeDerivedSelfHom _ 0 regularOrdinary_supported))

theorem regularDerived_commutativeEnd : CommutativeEnd
    ((toDerived (constantAlgebra (R := R) S)).obj (regularModule (constantAlgebra S))) := by
  apply commutativeEnd_reflect ordinaryDerivedEquivalence.functor
  exact commutativeEnd_of_iso (ordinaryDerivedEquivalenceFactors.app _).symm
    ((cochain_commutativeEnd_iff _).mpr
      (MaoLuMinimalization.supportedAt_commutativeDerivedEnd _ 0 regularOrdinary_supported regularOrdinaryZeroIso))

theorem singleRegular_derived_not_isZero [Nontrivial S] (p : ℤ) :
    ¬IsZero ((DerivedCategory.Q (C := ModuleCat S)).obj
      ((single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S))) := by
  intro hz
  let F := DerivedCategory.singleFunctor (ModuleCat S) p
  have h : F.map (𝟙 (ModuleCat.of S S))=F.map (0 : ModuleCat.of S S⟶ModuleCat.of S S) := by
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero]
    exact hz.eq_of_src _ _
  have he := F.map_injective h
  exact one_ne_zero (congrArg (fun f : ModuleCat.of S S⟶ModuleCat.of S S => f (1 : S)) he)

theorem regularDerived_not_isZero [Nontrivial S] :
    ¬IsZero ((toDerived (constantAlgebra (R := R) S)).obj (regularModule (constantAlgebra S))) := by
  intro hz
  apply singleRegular_derived_not_isZero (S := S) 0
  exact (regularDerivedOrdinaryIso (R := R) (S := S)).isZero_iff.mp
    (ordinaryDerivedEquivalence.functor.map_isZero hz)

end
end MaoLuExactModels
