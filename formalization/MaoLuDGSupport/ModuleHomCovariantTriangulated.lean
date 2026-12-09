import MaoLuDGSupport.ModuleHomConeTriangle
import MaoLuDGSupport.SignCommShift
import DGAlgebra.ModuleTriangulated
import DGAlgebra.ModuleHomHomotopyFunctor

/-! The covariant A-linear Hom functor is triangulated with the native target convention. -/

universe u
set_option maxHeartbeats 2000000
open CategoryTheory CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleHomCovariantSignedCommShift (M : LeftModule A) :
    (moduleHomCovariant M).CommShift ℤ :=
  signTwistCommShift (moduleHomCovariant M)

instance moduleHomHomotopyCovariant_commShift (M : LeftModule A) :
    (moduleHomHomotopyCovariant M).CommShift ℤ := by
  letI := moduleHomCovariantSignedCommShift M
  unfold moduleHomHomotopyCovariant
  exact CategoryTheory.Quotient.liftCommShift _ _ _ _

theorem moduleHomHomotopyFactors_commShift (M : LeftModule A) :
    letI := moduleHomCovariantSignedCommShift M
    NatTrans.CommShift (moduleHomHomotopyCovariantFactors M).hom ℤ := by
  letI := moduleHomCovariantSignedCommShift M
  unfold moduleHomHomotopyCovariantFactors
  exact CategoryTheory.Quotient.liftCommShift_compatibility _ _ _ _

def moduleHomSignedMapTriangleIso (M : LeftModule A) {N P : LeftModule A} (f : N ⟶ P) :
    letI := moduleHomCovariantSignedCommShift M
    (moduleHomCovariant M).mapTriangle.obj (moduleStandardTriangle f) ≅
      moduleHomStandardTriangle M f := by
  letI := moduleHomCovariantSignedCommShift M
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · simp only [moduleHomStandardTriangle, moduleStandardTriangle]
    rfl
  · simp only [moduleHomStandardTriangle, moduleStandardTriangle]
    rfl
  · change (moduleHomPostcomp M (moduleConeProj f) ≫
      (signIso 1 (moduleHomCovariantRightShiftIso M 1).symm).hom.app N) ≫
        (shiftFunctor (Complex.{u, u} R) (1 : ℤ)).map (𝟙 _) =
          𝟙 _ ≫ ((-moduleHomPostcomp M (moduleConeProj f)) ≫
            (moduleHomRightShiftIso M N 1).inv)
    simp only [signIso, Int.negOnePow_one,
      Units.neg_smul, one_smul, CategoryTheory.Functor.map_id, Category.id_comp]
    change moduleHomPostcomp M (moduleConeProj f) ≫ (-(moduleHomRightShiftIso M N 1).inv) =
      (-moduleHomPostcomp M (moduleConeProj f)) ≫ (moduleHomRightShiftIso M N 1).inv
    rw [Preadditive.comp_neg, Preadditive.neg_comp]

def moduleHomHomotopyStandardIso (M : LeftModule A) {N P : LeftModule A} (f : N ⟶ P) :
    (moduleHomHomotopyCovariant M).mapTriangle.obj (homotopyStandardTriangle f) ≅
      CochainComplex.mappingCone.triangleh (moduleHomPostcomp M f) := by
  letI := moduleHomCovariantSignedCommShift M
  letI := moduleHomHomotopyFactors_commShift M
  exact ((Functor.mapTriangleCompIso (toModuleHomotopy A)
      (moduleHomHomotopyCovariant M)).symm.app (moduleStandardTriangle f)) ≪≫
    ((Functor.mapTriangleIso (moduleHomHomotopyCovariantFactors M)).app
      (moduleStandardTriangle f)) ≪≫
    ((Functor.mapTriangleCompIso (moduleHomCovariant M)
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ))).app
        (moduleStandardTriangle f)) ≪≫
    (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).mapTriangle.mapIso
      (moduleHomSignedMapTriangleIso M f ≪≫ (moduleHomStandardTriangleIso M f).symm)

theorem moduleHomHomotopy_standard_distinguished (M : LeftModule A)
    {N P : LeftModule A} (f : N ⟶ P) :
    (moduleHomHomotopyCovariant M).mapTriangle.obj (homotopyStandardTriangle f) ∈
      distTriang (HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)) :=
  isomorphic_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished
    (moduleHomPostcomp M f)) _ (moduleHomHomotopyStandardIso M f)

instance moduleHomHomotopyCovariant_isTriangulated (M : LeftModule A) :
    (moduleHomHomotopyCovariant M).IsTriangulated where
  map_distinguished T hT := by
    change moduleDistinguishedTriangles A T at hT
    obtain ⟨N, P, f, ⟨e⟩⟩ := hT
    exact isomorphic_distinguished _ (moduleHomHomotopy_standard_distinguished M f) _
      ((moduleHomHomotopyCovariant M).mapTriangle.mapIso e)

end DGAlgebra
