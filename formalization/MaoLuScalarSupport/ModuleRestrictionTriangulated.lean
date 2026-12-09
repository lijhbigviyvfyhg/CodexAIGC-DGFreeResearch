import MaoLuScalarSupport.ModuleRestrictionCone
import DGAlgebra.ModuleTriangulated
import DGAlgebra.ModuleDerivedTriangulated

universe u
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

instance restrictScalarsHomotopy_commShift (u : A ⟶ B) :
    (restrictScalarsHomotopy u).CommShift ℤ := by
  unfold restrictScalarsHomotopy
  exact CategoryTheory.Quotient.liftCommShift _ _ _ _

instance restrictScalarsHomotopyFactors_commShift (u : A ⟶ B) :
    NatTrans.CommShift (restrictScalarsHomotopyFactors u).hom ℤ := by
  unfold restrictScalarsHomotopyFactors
  exact CategoryTheory.Quotient.liftCommShift_compatibility _ _ _ _

def restrictScalarsHomotopyStandardIso (u : A ⟶ B) {M N : LeftModule B} (f : M ⟶ N) :
    (restrictScalarsHomotopy u).mapTriangle.obj (homotopyStandardTriangle f) ≅
      homotopyStandardTriangle ((restrictScalars u).map f) :=
  ((Functor.mapTriangleCompIso (toModuleHomotopy B) (restrictScalarsHomotopy u)).symm.app
      (moduleStandardTriangle f)) ≪≫
    ((Functor.mapTriangleIso (restrictScalarsHomotopyFactors u)).app (moduleStandardTriangle f)) ≪≫
    ((Functor.mapTriangleCompIso (restrictScalars u) (toModuleHomotopy A)).app (moduleStandardTriangle f)) ≪≫
    (toModuleHomotopy A).mapTriangle.mapIso (restrictScalarsStandardTriangleIso u f)

instance restrictScalarsHomotopy_isTriangulated (u : A ⟶ B) :
    (restrictScalarsHomotopy u).IsTriangulated where
  map_distinguished T hT := by
    change moduleDistinguishedTriangles B T at hT
    obtain ⟨M, N, f, ⟨e⟩⟩ := hT
    exact isomorphic_distinguished _ (moduleStandardTriangle_distinguished ((restrictScalars u).map f)) _
      ((restrictScalarsHomotopy u).mapTriangle.mapIso e ≪≫ restrictScalarsHomotopyStandardIso u f)

def homotopyDerivedRestrictScalarsLifting (u : A ⟶ B) :
    Localization.Lifting (homotopyToDerived B) (homotopyQuasiIsomorphisms B)
      (restrictScalarsHomotopy u ⋙ homotopyToDerived A) (homotopyDerivedRestrictScalars u) :=
  ⟨homotopyDerivedRestrictScalarsFactors u⟩

instance homotopyDerivedRestrictScalars_commShift (u : A ⟶ B) :
    (homotopyDerivedRestrictScalars u).CommShift ℤ := by
  letI := homotopyDerivedRestrictScalarsLifting u
  exact Functor.commShiftOfLocalization (homotopyToDerived B) (homotopyQuasiIsomorphisms B) ℤ
    (restrictScalarsHomotopy u ⋙ homotopyToDerived A) (homotopyDerivedRestrictScalars u)

instance homotopyDerivedRestrictScalarsFactors_commShift (u : A ⟶ B) :
    NatTrans.CommShift (homotopyDerivedRestrictScalarsFactors u).hom ℤ := by
  letI := homotopyDerivedRestrictScalarsLifting u
  exact NatTrans.commShift_iso_hom_of_localization (homotopyToDerived B)
    (homotopyQuasiIsomorphisms B) ℤ (restrictScalarsHomotopy u ⋙ homotopyToDerived A)
      (homotopyDerivedRestrictScalars u)

instance homotopyDerivedRestrictScalars_isTriangulated (u : A ⟶ B) :
    (homotopyDerivedRestrictScalars u).IsTriangulated :=
  Functor.isTriangulated_of_precomp_iso (F := homotopyToDerived B)
    (G := homotopyDerivedRestrictScalars u) (homotopyDerivedRestrictScalarsFactors u)

end DGAlgebra
