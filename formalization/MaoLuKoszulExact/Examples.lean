import MaoLuKoszulExact.PaperExact
import MaoLuKoszulExact.DerivedUnitProperty
import MaoLuKoszulAdjunction.PaperGeneratorUnits
namespace MaoLuKoszulExact.Examples
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDual MaoLuDG MaoLuExt MaoLuKoszulBimodules
open MaoLuKoszulFunctors MaoLuKoszulAdjunction CochainComplex.HomComplex
noncomputable section
local instance (T : Type) [CommRing T] : HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _
def rational_enriched1  :=
  fullHomDGContravariant (koszulBimodule1 ℚ)

def rational_strictShift1  :=
  ModuleDGContravariantToModule.commShift (fullHomDGContravariant (koszulBimodule1 ℚ))

def rational_standardTriangle1 (N N' : LeftModule (dgAlgebra (data1 ℚ))) (f : N ⟶ N')  :=
  ModuleDGContravariantToModule.standardTriangleIso (fullHomDGContravariant (koszulBimodule1 ℚ)) f

def rational_homotopyExact1  :=
  homOpHomotopyFunctor_triangulated (koszulBimodule1 ℚ)

def rational_derivedExact1  :=
  koszulHomFunctor1_triangulated ℚ

def rational_reverseExact1  :=
  koszulReverseHomFunctor1_triangulated ℚ

def rational_unitTriangulated1  :=
  derivedUnitIsoProperty_triangulated (koszulBimodule1 ℚ) (koszulOppositeTarget1_isKInjective ℚ)

def rational_unitGenerated1 (G X : Derived (dgAlgebra (data1 ℚ))) (hG : IsIso ((derivedHomAdjunction (koszulBimodule1 ℚ)).unit.app G)) (hX : MaoLuFiniteCells.FiniteCell G X)  :=
  derivedUnit_finiteCellFromGenerator (koszulBimodule1 ℚ) (koszulOppositeTarget1_isKInjective ℚ) G hG hX

def rational_enriched2  :=
  fullHomDGContravariant (koszulBimodule2 ℚ)

def rational_strictShift2  :=
  ModuleDGContravariantToModule.commShift (fullHomDGContravariant (koszulBimodule2 ℚ))

def rational_standardTriangle2 (N N' : LeftModule (dgAlgebra (data2 ℚ))) (f : N ⟶ N')  :=
  ModuleDGContravariantToModule.standardTriangleIso (fullHomDGContravariant (koszulBimodule2 ℚ)) f

def rational_homotopyExact2  :=
  homOpHomotopyFunctor_triangulated (koszulBimodule2 ℚ)

def rational_derivedExact2  :=
  koszulHomFunctor2_triangulated ℚ

def rational_reverseExact2  :=
  koszulReverseHomFunctor2_triangulated ℚ

def rational_unitTriangulated2  :=
  derivedUnitIsoProperty_triangulated (koszulBimodule2 ℚ) (koszulOppositeTarget2_isKInjective ℚ)

def rational_unitGenerated2 (G X : Derived (dgAlgebra (data2 ℚ))) (hG : IsIso ((derivedHomAdjunction (koszulBimodule2 ℚ)).unit.app G)) (hX : MaoLuFiniteCells.FiniteCell G X)  :=
  derivedUnit_finiteCellFromGenerator (koszulBimodule2 ℚ) (koszulOppositeTarget2_isKInjective ℚ) G hG hX

def paper_enriched1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  fullHomDGContravariant (koszulBimodule1 K)

def paper_strictShift1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  ModuleDGContravariantToModule.commShift (fullHomDGContravariant (koszulBimodule1 K))

def paper_standardTriangle1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N N' : LeftModule (dgAlgebra (data1 K))) (f : N ⟶ N')  :=
  ModuleDGContravariantToModule.standardTriangleIso (fullHomDGContravariant (koszulBimodule1 K)) f

def paper_homotopyExact1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  homOpHomotopyFunctor_triangulated (koszulBimodule1 K)

def paper_derivedExact1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulHomFunctor1_triangulated K

def paper_reverseExact1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulReverseHomFunctor1_triangulated K

def paper_unitTriangulated1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  derivedUnitIsoProperty_triangulated (koszulBimodule1 K) (koszulOppositeTarget1_isKInjective K)

def paper_unitGenerated1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (G X : Derived (dgAlgebra (data1 K))) (hG : IsIso ((derivedHomAdjunction (koszulBimodule1 K)).unit.app G)) (hX : MaoLuFiniteCells.FiniteCell G X)  :=
  derivedUnit_finiteCellFromGenerator (koszulBimodule1 K) (koszulOppositeTarget1_isKInjective K) G hG hX

def paper_enriched2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  fullHomDGContravariant (koszulBimodule2 K)

def paper_strictShift2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  ModuleDGContravariantToModule.commShift (fullHomDGContravariant (koszulBimodule2 K))

def paper_standardTriangle2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N N' : LeftModule (dgAlgebra (data2 K))) (f : N ⟶ N')  :=
  ModuleDGContravariantToModule.standardTriangleIso (fullHomDGContravariant (koszulBimodule2 K)) f

def paper_homotopyExact2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  homOpHomotopyFunctor_triangulated (koszulBimodule2 K)

def paper_derivedExact2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulHomFunctor2_triangulated K

def paper_reverseExact2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulReverseHomFunctor2_triangulated K

def paper_unitTriangulated2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  derivedUnitIsoProperty_triangulated (koszulBimodule2 K) (koszulOppositeTarget2_isKInjective K)

def paper_unitGenerated2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (G X : Derived (dgAlgebra (data2 K))) (hG : IsIso ((derivedHomAdjunction (koszulBimodule2 K)).unit.app G)) (hX : MaoLuFiniteCells.FiniteCell G X)  :=
  derivedUnit_finiteCellFromGenerator (koszulBimodule2 K) (koszulOppositeTarget2_isKInjective K) G hG hX

def characteristic2_enriched1  :=
  fullHomDGContravariant (koszulBimodule1 (ZMod 2))

def characteristic2_strictShift1  :=
  ModuleDGContravariantToModule.commShift (fullHomDGContravariant (koszulBimodule1 (ZMod 2)))

def characteristic2_standardTriangle1 (N N' : LeftModule (dgAlgebra (data1 (ZMod 2)))) (f : N ⟶ N')  :=
  ModuleDGContravariantToModule.standardTriangleIso (fullHomDGContravariant (koszulBimodule1 (ZMod 2))) f

def characteristic2_homotopyExact1  :=
  homOpHomotopyFunctor_triangulated (koszulBimodule1 (ZMod 2))

def characteristic2_derivedExact1  :=
  koszulHomFunctor1_triangulated (ZMod 2)

def characteristic2_reverseExact1  :=
  koszulReverseHomFunctor1_triangulated (ZMod 2)

def characteristic2_unitTriangulated1  :=
  derivedUnitIsoProperty_triangulated (koszulBimodule1 (ZMod 2)) (koszulOppositeTarget1_isKInjective (ZMod 2))

def characteristic2_unitGenerated1 (G X : Derived (dgAlgebra (data1 (ZMod 2)))) (hG : IsIso ((derivedHomAdjunction (koszulBimodule1 (ZMod 2))).unit.app G)) (hX : MaoLuFiniteCells.FiniteCell G X)  :=
  derivedUnit_finiteCellFromGenerator (koszulBimodule1 (ZMod 2)) (koszulOppositeTarget1_isKInjective (ZMod 2)) G hG hX

def characteristic2_enriched2  :=
  fullHomDGContravariant (koszulBimodule2 (ZMod 2))

def characteristic2_strictShift2  :=
  ModuleDGContravariantToModule.commShift (fullHomDGContravariant (koszulBimodule2 (ZMod 2)))

def characteristic2_standardTriangle2 (N N' : LeftModule (dgAlgebra (data2 (ZMod 2)))) (f : N ⟶ N')  :=
  ModuleDGContravariantToModule.standardTriangleIso (fullHomDGContravariant (koszulBimodule2 (ZMod 2))) f

def characteristic2_homotopyExact2  :=
  homOpHomotopyFunctor_triangulated (koszulBimodule2 (ZMod 2))

def characteristic2_derivedExact2  :=
  koszulHomFunctor2_triangulated (ZMod 2)

def characteristic2_reverseExact2  :=
  koszulReverseHomFunctor2_triangulated (ZMod 2)

def characteristic2_unitTriangulated2  :=
  derivedUnitIsoProperty_triangulated (koszulBimodule2 (ZMod 2)) (koszulOppositeTarget2_isKInjective (ZMod 2))

def characteristic2_unitGenerated2 (G X : Derived (dgAlgebra (data2 (ZMod 2)))) (hG : IsIso ((derivedHomAdjunction (koszulBimodule2 (ZMod 2))).unit.app G)) (hX : MaoLuFiniteCells.FiniteCell G X)  :=
  derivedUnit_finiteCellFromGenerator (koszulBimodule2 (ZMod 2)) (koszulOppositeTarget2_isKInjective (ZMod 2)) G hG hX

end
end MaoLuKoszulExact.Examples
