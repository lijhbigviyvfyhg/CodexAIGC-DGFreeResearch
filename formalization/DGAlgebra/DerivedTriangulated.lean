import DGAlgebra.ModuleDerivedCohomology
import DGAlgebra.TriangulationTransfer

/-! Triangulation of the strict derived model and exactness of the comparison equivalence. -/

universe u

open CategoryTheory CategoryTheory.Pretriangulated

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

instance derivedPretriangulated : Pretriangulated (Derived A) :=
  TriangulationTransfer.pretriangulated (derivedEquivalence A).functor

instance derivedIsTriangulated : IsTriangulated (Derived A) :=
  TriangulationTransfer.isTriangulated (derivedEquivalence A).functor

instance derivedEquivalenceFunctor_isTriangulated : (derivedEquivalence A).functor.IsTriangulated :=
  TriangulationTransfer.isTriangulated_functor (derivedEquivalence A).functor

instance derivedEquivalenceInverse_isTriangulated : (derivedEquivalence A).inverse.IsTriangulated where
  map_distinguished T hT := by
    haveI : ((derivedEquivalence A).inverse ⋙ (derivedEquivalence A).functor).IsTriangulated :=
      (Functor.isTriangulated_iff_of_iso (derivedEquivalence A).counitIso).2 inferInstance
    change (derivedEquivalence A).functor.mapTriangle.obj
      ((derivedEquivalence A).inverse.mapTriangle.obj T) ∈ distTriang (HomotopyDerived A)
    exact isomorphic_distinguished _
      (((derivedEquivalence A).inverse ⋙ (derivedEquivalence A).functor).map_distinguished T hT) _
      ((Functor.mapTriangleCompIso (derivedEquivalence A).inverse
        (derivedEquivalence A).functor).symm.app T)

instance derivedCohomology_isHomological (n : ℤ) : (derivedCohomology A n).IsHomological :=
  Functor.IsHomological.of_iso (derivedEquivalenceCohomologyIso A n)

instance strictToHomotopyDerived_additive : (strictToHomotopyDerived A).Additive :=
  inferInstanceAs (toModuleHomotopy A ⋙ homotopyToDerived A).Additive

instance toDerived_additive : (toDerived A).Additive := by
  letI : (toDerived A ⋙ (derivedEquivalence A).functor).Additive :=
    Functor.additive_of_iso (derivedEquivalenceFunctorFactors A).symm
  exact Functor.additive_of_comp_faithful _ (derivedEquivalence A).functor

instance derivedEquivalenceFunctorFactors_commShift :
    NatTrans.CommShift (derivedEquivalenceFunctorFactors A).hom ℤ := by
  letI : Localization.Lifting (toDerived A) (quasiIsomorphisms A)
      (strictToHomotopyDerived A) (derivedEquivalence A).functor :=
    ⟨derivedEquivalenceFunctorFactors A⟩
  exact NatTrans.commShift_iso_hom_of_localization (toDerived A) (quasiIsomorphisms A) ℤ
    (strictToHomotopyDerived A) (derivedEquivalence A).functor

theorem derivedStandardTriangle_distinguished {M N : LeftModule A} (f : M ⟶ N) :
    derivedStandardTriangle f ∈ distTriang (HomotopyDerived A) :=
  isomorphic_distinguished _
    ((homotopyToDerived A).map_distinguished _ (moduleStandardTriangle_distinguished f)) _
    ((Functor.mapTriangleCompIso (toModuleHomotopy A) (homotopyToDerived A)).app
      (moduleStandardTriangle f))

def strictDerivedStandardTriangle {M N : LeftModule A} (f : M ⟶ N) : Triangle (Derived A) :=
  (toDerived A).mapTriangle.obj (moduleStandardTriangle f)

theorem strictDerivedStandardTriangle_distinguished {M N : LeftModule A} (f : M ⟶ N) :
    strictDerivedStandardTriangle A f ∈ distTriang (Derived A) := by
  change (derivedEquivalence A).functor.mapTriangle.obj
    ((toDerived A).mapTriangle.obj (moduleStandardTriangle f)) ∈ distTriang (HomotopyDerived A)
  exact isomorphic_distinguished _ (derivedStandardTriangle_distinguished A f) _
    ((Functor.mapTriangleCompIso (toDerived A) (derivedEquivalence A).functor).symm.app
        (moduleStandardTriangle f) ≪≫
      (Functor.mapTriangleIso (derivedEquivalenceFunctorFactors A)).app (moduleStandardTriangle f))

end DGAlgebra
