import MaoLuScalarSupport.ModuleHomEnrichedComposition

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleTensorCurry_apply {M N : LeftModule A} {T : Complex.{u,u} R}
    (f : InternalModule.rightTensor M T ⟶ N) (j : ℤ) (t : T.X j)
    (i q : ℤ) (h : i + j = q) (m : M.X.X i) :
    ((moduleTensorCurry f).f j t).val.v i q h m =
      (j * i).negOnePow • f.hom.f q (ιTensorObj M.X T i j q h (m ⊗ₜ[R] t)) :=
  complexLeftCurry_v f.hom j t i q h m

theorem moduleHomEvaluation_apply (M N : LeftModule A) (i j q : ℤ) (h : i + j = q)
    (m : M.X.X i) (f : aLinearCochains M N j) :
    (moduleHomEvaluation M N).hom.f q
        (ιTensorObj M.X (moduleHomComplex M N) i j q h (m ⊗ₜ[R] f)) =
      (i * j).negOnePow • f.val.v i q (by omega) m := by
  rw [moduleHomEvaluation_hom,
    ← complexLeftUncurry_eq_uncurry (moduleHomComplexInclusion M N)]
  exact complexLeftUncurry_apply (moduleHomComplexInclusion M N) i j q h m f

end DGAlgebra
