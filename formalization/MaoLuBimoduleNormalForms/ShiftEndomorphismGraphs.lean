import MaoLuBimoduleNormalForms.ShiftedRegularStalk
import MaoLuBimoduleNormalForms.TwistedStalkNormalForm
import MaoLuDPicTwists.RightRestrictionTensor
import MaoLuShiftTwists.TensorFlatModel

namespace MaoLuBimoduleNormalForms
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod MaoLuRightActions MaoLuCentralBimod MaoLuQuasiIsoPicard MaoLuDPicTwists
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def shiftEndomorphismGraphIso (n : ℤ) (φ : S→ₐ[R]S) :
    (centralShift (R := R) (S := S) n).tensorBimod (graph (constantAlgebraMap φ))≅
      restrictedCentral (shiftedRegular (R := R) (S := S) n) φ :=
  rightRestrictionTensorIso (constantAlgebraMap φ) (centralShift n) (Bimod.regular _)≪≫
    (InternalBimodule.restrictRight (constantAlgebraMap φ)).mapIso (Bimod.rightUnitorBimod (centralShift n))

variable {k : Type} [Field k] [Algebra k S]

/-- Actual derived tensor comparison with the specified noninvertible graph.
The graph's left regular module is K-flat; no inverse of φ is used. -/
def twistedStalkDerivedShiftGraphIso (p : ℤ) (φ : S→ₐ[k]S) :
    (toDerivedBimodule _ _).obj (twistedStalk p φ)≅
      (toDerivedBimodule _ _).obj (centralShift (R := k) (S := S) (-p))⊗
        (toDerivedBimodule _ _).obj (graph (constantAlgebraMap φ)) :=
  (toDerivedBimodule _ _).mapIso (twistedStalkRestrictedShiftIso p φ)≪≫
    (toDerivedBimodule _ _).mapIso (shiftEndomorphismGraphIso (-p) φ).symm≪≫
      (MaoLuShiftTwists.derivedTensorOfLeftFlatIso (constantAlgebra (R := k) S)
        (centralShift (-p)) (graph (constantAlgebraMap φ)) (graph_left_kFlat _)).symm

theorem truncated3_every_tilting_shiftEndomorphismGraph
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) (constantAlgebra (MaoLuExt.Truncated k 3)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 3)) P) :
    ∃ n : ℤ, ∃ φ : (MaoLuExt.Truncated k 3)→ₐ[k](MaoLuExt.Truncated k 3),
      Nonempty (P≅(toDerivedBimodule _ _).obj (centralShift n)⊗
        (toDerivedBimodule _ _).obj (graph (constantAlgebraMap φ))) := by
  obtain ⟨p,φ,⟨e⟩⟩ := truncated3_every_tilting_twistedStalk P hP
  exact ⟨-p,φ,⟨e≪≫twistedStalkDerivedShiftGraphIso p φ⟩⟩

theorem truncated4_every_tilting_shiftEndomorphismGraph
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) (constantAlgebra (MaoLuExt.Truncated k 4)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 4)) P) :
    ∃ n : ℤ, ∃ φ : (MaoLuExt.Truncated k 4)→ₐ[k](MaoLuExt.Truncated k 4),
      Nonempty (P≅(toDerivedBimodule _ _).obj (centralShift n)⊗
        (toDerivedBimodule _ _).obj (graph (constantAlgebraMap φ))) := by
  obtain ⟨p,φ,⟨e⟩⟩ := truncated4_every_tilting_twistedStalk P hP
  exact ⟨-p,φ,⟨e≪≫twistedStalkDerivedShiftGraphIso p φ⟩⟩

end
end MaoLuBimoduleNormalForms
