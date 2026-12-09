import MaoLuLocalPicard.RestrictedShiftAutomorphisms
import MaoLuBimoduleNormalForms.TwistedStalkNormalForm
import MaoLuInvariants.Frobenius

namespace MaoLuLocalPicard
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuRightActions MaoLuCentralBimod MaoLuDerivedTensor MaoLuBimoduleNormalForms MaoLuShiftTwists
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

theorem automorphism_normal_form_of_twistedStalk_form [FiniteDimensional k S]
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S))
    (hP : IsTwoSidedTilting (constantAlgebra S) P)
    (hform : ∃ p : ℤ, ∃ φ : S→ₐ[k]S, Nonempty (P≅(toDerivedBimodule _ _).obj (twistedStalk p φ))) :
    ∃ n : ℤ, ∃ σ : S≃ₐ[k]S, Nonempty (P≅(toDerivedBimodule _ _).obj (rightTwistedShift σ n)) := by
  obtain ⟨p,φ,⟨e⟩⟩ := hform
  let A := constantAlgebra (R := k) S
  let e' := e≪≫(toDerivedBimodule A A).mapIso (twistedStalkRestrictedShiftIso p φ)
  have hN := twoSidedTilting_of_iso e'.symm hP
  let σ := tiltingRestrictedShiftAutomorphism (-p) φ hN
  refine ⟨-p,σ,?_⟩
  change Nonempty (P≅(toDerivedBimodule A A).obj (restrictedCentral (shiftedRegular (-p)) φ))
  exact ⟨e'⟩

theorem truncated3_every_tilting_automorphism_normal_form
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) (constantAlgebra (MaoLuExt.Truncated k 3)))
    (hP : IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 3)) P) :
    ∃ n : ℤ, ∃ σ : (MaoLuExt.Truncated k 3)≃ₐ[k](MaoLuExt.Truncated k 3),
      Nonempty (P≅(toDerivedBimodule _ _).obj (rightTwistedShift σ n)) := by
  letI : FiniteDimensional k (MaoLuExt.Truncated k 3) := Module.Finite.of_basis (MaoLuExt.truncatedBasis k 3)
  exact automorphism_normal_form_of_twistedStalk_form P hP (truncated3_every_tilting_twistedStalk P hP)

theorem truncated4_every_tilting_automorphism_normal_form
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) (constantAlgebra (MaoLuExt.Truncated k 4)))
    (hP : IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 4)) P) :
    ∃ n : ℤ, ∃ σ : (MaoLuExt.Truncated k 4)≃ₐ[k](MaoLuExt.Truncated k 4),
      Nonempty (P≅(toDerivedBimodule _ _).obj (rightTwistedShift σ n)) := by
  letI : FiniteDimensional k (MaoLuExt.Truncated k 4) := Module.Finite.of_basis (MaoLuExt.truncatedBasis k 4)
  exact automorphism_normal_form_of_twistedStalk_form P hP (truncated4_every_tilting_twistedStalk P hP)

end
end MaoLuLocalPicard
