import MaoLuCY.FiniteDualModule
import MaoLuDual.ResolutionComparison
import MaoLuDual.SplitAugmentation

namespace MaoLuCY
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def pairDiagonalResolutionOfQuasiIso (A : DGAlgebra.Algebra R) (c : MaurerPair A)
    (h : IsQuasiIso (diagonalFiniteAugmentation3 c)) : KProjectiveResolution (diagonal A) where
  source := (pairCellData (envelopingMaurerPair c)).source
  map := diagonalFiniteAugmentation3 c
  projective := (pairCellData (envelopingMaurerPair c)).isKProjective_source
  quasiIso := h

def tripleDiagonalResolutionOfQuasiIso (A : DGAlgebra.Algebra R) (c : MaurerTriple A)
    (h : IsQuasiIso (diagonalFiniteAugmentation4 c)) : KProjectiveResolution (diagonal A) where
  source := (tripleCellData (envelopingMaurerTriple c)).source
  map := diagonalFiniteAugmentation4 c
  projective := (tripleCellData (envelopingMaurerTriple c)).isKProjective_source
  quasiIso := h

def rightConvertedQuasiIso (A : DGAlgebra.Algebra R) {M N : LeftModule (enveloping A A)}
    (f : M ⟶ N) (h : IsQuasiIso f) :
    (toDerivedBimodule (baseAlgebra R) (enveloping A A)).obj ((envelopingRightFunctor A).obj M) ≅
      (toDerivedBimodule (baseAlgebra R) (enveloping A A)).obj ((envelopingRightFunctor A).obj N) := by
  haveI : IsIso ((toDerivedBimodule (baseAlgebra R) (enveloping A A)).map
      ((envelopingRightFunctor A).map f)) :=
    (toDerivedBimodule_map_isIso_iff _ _ _).2 h
  exact asIso ((toDerivedBimodule (baseAlgebra R) (enveloping A A)).map
    ((envelopingRightFunctor A).map f))

/-- The finite-model calculation yields the actual inverse dual only after exactness is supplied. -/
def inverseDualPairIsoOfQuasiIso (A : DGAlgebra.Algebra R) (c : MaurerPair A)
    (h : IsQuasiIso (diagonalFiniteAugmentation3 c)) :
    inverseDualRightDerived A ≅ diagonalRightDerived A :=
  (inverseDualResolutionIso A (pairDiagonalResolutionOfQuasiIso A c h)).symm ≪≫
    ((toDerivedBimodule (baseAlgebra R) (enveloping A A)).mapIso (pairDualModuleIso A c)).symm ≪≫
    rightConvertedQuasiIso A (diagonalFiniteAugmentation3 c) h

/-- The four-cell version retains the same explicit, unproved augmentation hypothesis. -/
def inverseDualTripleIsoOfQuasiIso (A : DGAlgebra.Algebra R) (c : MaurerTriple A)
    (h : IsQuasiIso (diagonalFiniteAugmentation4 c)) :
    inverseDualRightDerived A ≅ diagonalRightDerived A :=
  (inverseDualResolutionIso A (tripleDiagonalResolutionOfQuasiIso A c h)).symm ≪≫
    ((toDerivedBimodule (baseAlgebra R) (enveloping A A)).mapIso (tripleDualModuleIso A c)).symm ≪≫
    rightConvertedQuasiIso A (diagonalFiniteAugmentation4 c) h

theorem diagonalFiniteAugmentation3_quasiIso_iff_mono (A : DGAlgebra.Algebra R) (c : MaurerPair A) :
    IsQuasiIso (diagonalFiniteAugmentation3 c) ↔
      ∀ q : ℤ, Mono (homologyMap (diagonalFiniteAugmentation3 c).hom q) := by
  constructor
  · intro h q
    haveI : QuasiIso (diagonalFiniteAugmentation3 c).hom := h
    infer_instance
  · intro h
    change QuasiIso (diagonalFiniteAugmentation3 c).hom
    rw [quasiIso_iff]
    intro q
    rw [quasiIsoAt_iff_isIso_homologyMap]
    haveI := h q
    haveI := diagonalFiniteAugmentation3_homology_epi c q
    exact isIso_of_mono_of_epi _

theorem diagonalFiniteAugmentation4_quasiIso_iff_mono (A : DGAlgebra.Algebra R) (c : MaurerTriple A) :
    IsQuasiIso (diagonalFiniteAugmentation4 c) ↔
      ∀ q : ℤ, Mono (homologyMap (diagonalFiniteAugmentation4 c).hom q) := by
  constructor
  · intro h q
    haveI : QuasiIso (diagonalFiniteAugmentation4 c).hom := h
    infer_instance
  · intro h
    change QuasiIso (diagonalFiniteAugmentation4 c).hom
    rw [quasiIso_iff]
    intro q
    rw [quasiIsoAt_iff_isIso_homologyMap]
    haveI := h q
    haveI := diagonalFiniteAugmentation4_homology_epi c q
    exact isIso_of_mono_of_epi _

end
end MaoLuCY
