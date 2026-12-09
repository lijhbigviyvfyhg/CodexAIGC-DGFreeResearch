import MaoLuFiniteCohomology.Support.ModuleShortExact
import DGAlgebra.ModuleConeDesc
import DGAlgebra.DerivedTriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

universe u
open CategoryTheory HomologicalComplex
open CategoryTheory.Pretriangulated
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleConeDescShortComplex (S : ShortComplex (LeftModule A)) : moduleCone S.f ⟶ S.X₃ :=
  moduleConeDesc S.f 0 S.g (by rw [S.zero]; simp)

@[simp]
theorem moduleConeInr_descShortComplex (S : ShortComplex (LeftModule A)) :
    moduleConeInr S.f ≫ moduleConeDescShortComplex S = S.g :=
  moduleConeInr_desc S.f 0 S.g _

theorem moduleConeDescShortComplex_hom (S : ShortComplex (LeftModule A)) :
    (moduleConeDescShortComplex S).hom = CochainComplex.mappingCone.descShortComplex
      (S.map (forgetModule A)) := rfl

theorem moduleConeDescShortComplex_quasiIso (S : ShortComplex (LeftModule A)) (hS : S.ShortExact) :
    IsQuasiIso (moduleConeDescShortComplex S) := by
  change QuasiIso (moduleConeDescShortComplex S).hom
  rw [moduleConeDescShortComplex_hom]
  exact CochainComplex.mappingCone.quasiIso_descShortComplex ((moduleShortExact_iff_underlying A S).1 hS)

def moduleConeDescShortComplexDerivedIso (S : ShortComplex (LeftModule A)) (hS : S.ShortExact) :
    (strictToHomotopyDerived A).obj (moduleCone S.f) ≅ (strictToHomotopyDerived A).obj S.X₃ := by
  let q := (toModuleHomotopy A).map (moduleConeDescShortComplex S)
  letI : IsIso ((homotopyToDerived A).map q) :=
    (homotopyToDerived_map_isIso_iff A q).2 ((toModuleHomotopy_mem_quasiIso_iff A _).2
      (moduleConeDescShortComplex_quasiIso S hS))
  exact asIso ((homotopyToDerived A).map q)

def moduleShortExactTriangle (S : ShortComplex (LeftModule A)) (hS : S.ShortExact) :
    Triangle (HomotopyDerived A) :=
  Triangle.mk ((strictToHomotopyDerived A).map S.f) ((strictToHomotopyDerived A).map S.g)
    ((moduleConeDescShortComplexDerivedIso S hS).inv ≫ (derivedStandardTriangle S.f).mor₃)

def moduleShortExactTriangleIso (S : ShortComplex (LeftModule A)) (hS : S.ShortExact) :
    derivedStandardTriangle S.f ≅ moduleShortExactTriangle S hS := by
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (moduleConeDescShortComplexDerivedIso S hS) ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (strictToHomotopyDerived A).map (moduleConeInr S.f) ≫
      (strictToHomotopyDerived A).map (moduleConeDescShortComplex S) =
        𝟙 _ ≫ (strictToHomotopyDerived A).map S.g
    rw [← Functor.map_comp, moduleConeInr_descShortComplex, Category.id_comp]
  · change (derivedStandardTriangle S.f).mor₃ ≫
        (CategoryTheory.shiftFunctor (HomotopyDerived A) (1 : ℤ)).map (𝟙 _) =
      (moduleConeDescShortComplexDerivedIso S hS).hom ≫
        ((moduleConeDescShortComplexDerivedIso S hS).inv ≫ (derivedStandardTriangle S.f).mor₃)
    rw [CategoryTheory.Functor.map_id, Iso.hom_inv_id_assoc, Category.comp_id]

theorem moduleShortExactTriangle_distinguished (S : ShortComplex (LeftModule A)) (hS : S.ShortExact) :
    moduleShortExactTriangle S hS ∈ distTriang (HomotopyDerived A) :=
  isomorphic_distinguished _ (derivedStandardTriangle_distinguished A S.f) _ (moduleShortExactTriangleIso S hS).symm

end DGAlgebra
