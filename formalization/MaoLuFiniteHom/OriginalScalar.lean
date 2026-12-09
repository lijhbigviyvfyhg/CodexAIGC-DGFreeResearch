import MaoLuFiniteHom.OriginalDegreewise
import MaoLuFiniteHom.ScalarTransport
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

namespace MaoLuFiniteHom
open CategoryTheory CategoryTheory.Linear HomologicalComplex DGAlgebra MaoLuDG MaoLuExt MaoLuBimod MaoLuDual
noncomputable section
variable {k : Type} [Field k]

def originalZeroPieceEquiv : zAlgPiece k 0 ≃ₗ[k] k :=
  LinearEquiv.ofBijective
    ((MaoLuResolution.augmentation k).toLinearMap.comp (zAlgPiece k 0).subtype) (by
      constructor
      · intro x y h
        change MaoLuResolution.augmentation k x.val = MaoLuResolution.augmentation k y.val at h
        have hc : wordCoeff [] x.val = wordCoeff [] y.val := by
          simpa only [MaoLuResolution.augmentation_eq_coeff] using h
        apply Subtype.ext
        exact (degree_zero_scalar x.property.1).trans
          ((congrArg (algebraMap k (MaoLuResolution.A k)) hc).trans (degree_zero_scalar y.property.1).symm)
      · intro r
        refine ⟨⟨algebraMap k (MaoLuResolution.A k) r, (zDegree_nat 0 _).2 (inDegree_scalar r)⟩, ?_⟩
        change MaoLuResolution.augmentation k (algebraMap k (MaoLuResolution.A k) r) = r
        simp)

def originalHomologyZeroIso (D : DGData k) : (dgAlgebra D).X.homology 0 ≅ (dgAlgebra D).X.X 0 := by
  let K := (dgAlgebra D).X
  let e := K.isoSc' (-1) 0 1 (by simp) (by simp)
  refine (ShortComplex.homologyFunctor (ModuleCat k)).mapIso e ≪≫
    (ShortComplex.HomologyData.ofZeros (K.sc' (-1) 0 1) ?_ ?_).left.homologyIso
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (dgAlgebra D).X.d (-1) 0 x = 0
    rw [MaoLuFiniteCohomology.original_negative_zero (by omega) x, map_zero]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (dgAlgebra D).X.d 0 1 x = 0
    obtain ⟨r, hr⟩ := MaoLuExact.paper_zero_scalar k D x
    rw [hr, map_smul, unitElem_closed, smul_zero]

def originalRegularScalarLinearEquiv (D : DGData k) :
    k ≃ₗ[k] End ((toDerived (dgAlgebra D)).obj (regularModule (dgAlgebra D))) :=
  originalZeroPieceEquiv.symm.trans
    ((originalHomologyZeroIso D).symm.toLinearEquiv.trans
      (((derivedCohomologyFactors (dgAlgebra D) 0).app (regularModule (dgAlgebra D))).symm.toLinearEquiv.trans
        ((regularDerivedCohomologyEquiv (dgAlgebra D) _ 0).trans
          (Linear.homCongr k (Iso.refl _)
            ((shiftFunctorZero (Derived (dgAlgebra D)) ℤ).app _)))))

theorem original_regular_scalar_bijective (D : DGData k) :
    Function.Bijective (algebraMap k (End ((toDerived (dgAlgebra D)).obj (regularModule (dgAlgebra D))))) :=
  _root_.bijective_algebraMap_of_linearEquiv (originalRegularScalarLinearEquiv D)

/-- A finite-dimensional endomorphism domain over an algebraically closed field
has no extra endomorphisms beyond the scalar maps. -/
theorem scalar_bijective_of_finite_domain {C : Type*} [Category C] [Preadditive C] [Linear k C]
    [IsAlgClosed k] (X : C) [Module.Finite k (End X)] [IsDomain (End X)] :
    Function.Bijective (algebraMap k (End X)) :=
  IsAlgClosed.algebraMap_bijective_of_isIntegral

end
end MaoLuFiniteHom
