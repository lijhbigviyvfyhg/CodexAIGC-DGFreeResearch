import MaoLuTensorSupport.ModuleDGFunctorTriangle
import MaoLuDGSupport.ModuleDGFunctorHomotopy
import DGAlgebra.ModuleTriangulated

universe u
open CategoryTheory CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra.ModuleDGFunctor
variable {R : Type u} [CommRing R] {A : Algebra R} (F : ModuleDGFunctor A)

instance toHomotopy_commShift : F.toHomotopy.CommShift ℤ := by
  letI := F.signedCommShift
  unfold toHomotopy
  exact CategoryTheory.Quotient.liftCommShift _ _ _ _

theorem toHomotopyFactors_commShift :
    letI := F.signedCommShift
    NatTrans.CommShift F.toHomotopyFactors.hom ℤ := by
  letI := F.signedCommShift
  unfold toHomotopyFactors
  exact CategoryTheory.Quotient.liftCommShift_compatibility _ _ _ _

def homotopyStandardIso {M N : LeftModule A} (f : M ⟶ N) :
    F.toHomotopy.mapTriangle.obj (homotopyStandardTriangle f) ≅
      CochainComplex.mappingCone.triangleh (F.toFunctor.map f) := by
  letI := F.signedCommShift
  letI := F.toHomotopyFactors_commShift
  exact ((Functor.mapTriangleCompIso (toModuleHomotopy A) F.toHomotopy).symm.app
      (moduleStandardTriangle f)) ≪≫
    ((Functor.mapTriangleIso F.toHomotopyFactors).app (moduleStandardTriangle f)) ≪≫
    ((Functor.mapTriangleCompIso F.toFunctor
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ))).app (moduleStandardTriangle f)) ≪≫
    (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).mapTriangle.mapIso
      (F.signedMapTriangleIso f ≪≫ (F.standardTriangleIso f).symm)

theorem homotopy_standard_distinguished {M N : LeftModule A} (f : M ⟶ N) :
    F.toHomotopy.mapTriangle.obj (homotopyStandardTriangle f) ∈
      distTriang (HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)) :=
  isomorphic_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished (F.toFunctor.map f))
    _ (F.homotopyStandardIso f)

instance toHomotopy_isTriangulated : F.toHomotopy.IsTriangulated where
  map_distinguished T hT := by
    change moduleDistinguishedTriangles A T at hT
    obtain ⟨M, N, f, ⟨e⟩⟩ := hT
    exact isomorphic_distinguished _ (F.homotopy_standard_distinguished f) _
      (F.toHomotopy.mapTriangle.mapIso e)

end DGAlgebra.ModuleDGFunctor
