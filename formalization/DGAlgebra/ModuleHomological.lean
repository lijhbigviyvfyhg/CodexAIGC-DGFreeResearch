import DGAlgebra.ModuleTriangulated
import DGAlgebra.DerivedComparison
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor

/-! Cohomology sends distinguished DG-module triangles to exact sequences. -/

universe u

open CategoryTheory HomologicalComplex
open CategoryTheory.Pretriangulated

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

instance moduleCohomology_additive (n : ℤ) : (moduleCohomology A n).Additive :=
  inferInstanceAs (forgetModule A ⋙
    HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n).Additive

instance homotopyModuleCohomology_additive (n : ℤ) :
    (homotopyModuleCohomology A n).Additive := by
  letI : (toModuleHomotopy A ⋙ homotopyModuleCohomology A n).Additive :=
    Functor.additive_of_iso (homotopyModuleCohomologyFactors A n).symm
  exact Functor.additive_of_full_essSurj_comp (toModuleHomotopy A) _

def homotopyCohomologyComparison (M : LeftModule A) (n : ℤ) :
    (homotopyModuleCohomology A n).obj ((toModuleHomotopy A).obj M) ≅
      (HomotopyCategory.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n).obj
        ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj M.X) :=
  (homotopyModuleCohomologyFactors A n).app M ≪≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat R) (ComplexShape.up ℤ) n).symm.app M.X

theorem homotopyCohomologyComparison_naturality {M N : LeftModule A} (f : M ⟶ N) (n : ℤ) :
    (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f) ≫
      (homotopyCohomologyComparison A N n).hom =
        (homotopyCohomologyComparison A M n).hom ≫
          (HomotopyCategory.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n).map
            ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f.hom) := by
  change (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f) ≫
    ((homotopyModuleCohomologyFactors A n).hom.app N ≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat R) (ComplexShape.up ℤ) n).inv.app N.X) =
    ((homotopyModuleCohomologyFactors A n).hom.app M ≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat R) (ComplexShape.up ℤ) n).inv.app M.X) ≫ _
  have hA : (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f) ≫
      (homotopyModuleCohomologyFactors A n).hom.app N =
    (homotopyModuleCohomologyFactors A n).hom.app M ≫
      (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n).map f.hom :=
    (homotopyModuleCohomologyFactors A n).hom.naturality f
  rw [← Category.assoc, hA, Category.assoc]
  change (homotopyModuleCohomologyFactors A n).hom.app M ≫
    ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n).map f.hom ≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat R) (ComplexShape.up ℤ) n).inv.app N.X) = _
  rw [(HomotopyCategory.homologyFunctorFactors (ModuleCat R)
    (ComplexShape.up ℤ) n).inv.naturality f.hom, Category.assoc]
  rfl

theorem homotopyStandardTriangle_cohomology_exact {M N : LeftModule A} (f : M ⟶ N) (n : ℤ) :
    ((shortComplexOfDistTriangle (homotopyStandardTriangle f)
      (moduleStandardTriangle_distinguished f)).map (homotopyModuleCohomology A n)).Exact := by
  have h := Functor.map_distinguished_exact
    (HomotopyCategory.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n)
    (CochainComplex.mappingCone.triangleh f.hom)
      (HomotopyCategory.mappingCone_triangleh_distinguished f.hom)
  exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
    (homotopyCohomologyComparison A M n) (homotopyCohomologyComparison A N n)
    (homotopyCohomologyComparison A (moduleCone f) n)
    (homotopyCohomologyComparison_naturality A f n).symm
    (homotopyCohomologyComparison_naturality A (moduleConeInr f) n).symm)).2 h

instance homotopyModuleCohomology_isHomological (n : ℤ) :
    (homotopyModuleCohomology A n).IsHomological :=
  Functor.IsHomological.mk' _ (fun T hT => by
    obtain ⟨M, N, f, ⟨e⟩⟩ := hT
    exact ⟨homotopyStandardTriangle f, e, homotopyStandardTriangle_cohomology_exact A f n⟩)

end DGAlgebra
