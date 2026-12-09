import MaoLuCompact.DerivedCompact
import MaoLuCompact.HomCoproduct

namespace MaoLuCompact
open CategoryTheory HomologicalComplex Limits DGAlgebra MaoLuDual
noncomputable section
variable {R : Type} [CommRing R]

/-- Homological smoothness uses compactness of the actual diagonal in D(Aᵉ). -/
def HomologicallySmooth (A : DGAlgebra.Algebra R) : Prop :=
  ∀ I : Type, PreservesColimitsOfShape (Discrete I)
    (preadditiveCoyonedaObj ((strictToHomotopyDerived (MaoLuBimod.enveloping A A)).obj (MaoLuBimod.diagonal A)))

/-- The standard zero-dimensional bimodule Calabi--Yau conditions: smoothness
and the actual derived inverse-dual/diagonal isomorphism. -/
def ZeroCalabiYau (A : DGAlgebra.Algebra R) : Prop :=
  HomologicallySmooth A ∧ Nonempty (MaoLuDual.inverseDualRightDerived A ≅ MaoLuCY.diagonalRightDerived A)

theorem a1_diagonal_compact (R : Type) [CommRing R] :
    IsCompact.{1,1,0} ((strictToHomotopyDerived (MaoLuA1Diagonal.E1 R)).obj (MaoLuBimod.diagonal (MaoLuA1Diagonal.A1 R))) := by
  exact isCompact_of_iso
    ((MaoLuA1Diagonal.a1DiagonalResolution R).derivedIso (MaoLuA1Diagonal.E1 R))
    (finiteCell_derived_compact (MaoLuCY.pairCellData (diagonalCoefficients1 R)))

theorem a2_diagonal_compact (R : Type) [CommRing R] :
    IsCompact.{1,1,0} ((strictToHomotopyDerived (MaoLuFreeDiagonal.E2 R)).obj (MaoLuBimod.diagonal (MaoLuFreeDiagonal.A2 R))) := by
  exact isCompact_of_iso
    ((MaoLuFreeDiagonal.a2DiagonalResolution R).derivedIso (MaoLuFreeDiagonal.E2 R))
    (finiteCell_derived_compact (MaoLuCY.tripleCellData (diagonalCoefficients2 R)))

theorem a1_homologically_smooth (R : Type) [CommRing R] : HomologicallySmooth (MaoLuA1Diagonal.A1 R) :=
  fun I => hom_preservesCoproductsOfShape.{1,1,0} _ (a1_diagonal_compact R) I

theorem a2_homologically_smooth (R : Type) [CommRing R] : HomologicallySmooth (MaoLuFreeDiagonal.A2 R) :=
  fun I => hom_preservesCoproductsOfShape.{1,1,0} _ (a2_diagonal_compact R) I

theorem a1_zeroCalabiYau (R : Type) [CommRing R] : ZeroCalabiYau (MaoLuA1Diagonal.A1 R) :=
  ⟨a1_homologically_smooth R,⟨MaoLuA1Diagonal.a1InverseDualIso R⟩⟩

theorem a2_zeroCalabiYau (R : Type) [CommRing R] : ZeroCalabiYau (MaoLuFreeDiagonal.A2 R) :=
  ⟨a2_homologically_smooth R,⟨MaoLuFreeDiagonal.a2InverseDualIso R⟩⟩

end
end MaoLuCompact
