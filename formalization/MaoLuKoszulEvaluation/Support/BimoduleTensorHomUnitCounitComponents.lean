import MaoLuKoszulEvaluation.Support.BimoduleHomRightActionComponents

/-! The actual strict tensor-Hom adjunction has explicit homogeneous unit and counit components. -/

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B A : Algebra R}

theorem bimoduleTensorHomAdjunction_unit_v (P : Bimod B A) (N : LeftModule A)
    (j : ℤ) (n : N.X.X j) (i q : ℤ) (h : i + j = q) (p : P.X.X i) :
    (((bimoduleTensorHomAdjunction P).unit.app N).hom.f j n).val.v i q h p =
      (j * i).negOnePow • (bimoduleTensorπ P N).f q
        (ιTensorObj P.X N.X i j q h (p ⊗ₜ[R] n)) := by
  change (((bimoduleTensorHomEquiv P N ((bimoduleTensorModuleFunctor P).obj N)) (𝟙 _)).hom.f j n).val.v i q h p = _
  rw [bimoduleTensorHomEquiv_apply_v]
  change (j * i).negOnePow • (bimoduleTensorπ P N ≫ 𝟙 _).f q
    (ιTensorObj P.X N.X i j q h (p ⊗ₜ[R] n)) = _
  rw [Category.comp_id]

theorem bimoduleTensorHomAdjunction_counit_apply_π (P : Bimod B A) (M : LeftModule B)
    (i j q : ℤ) (h : i + j = q) (p : P.X.X i)
    (z : aLinearCochains (InternalBimodule.toLeftModule P) M j) :
    ((bimoduleTensorHomAdjunction P).counit.app M).hom.f q
        ((bimoduleTensorπ P ((bimoduleHomModuleFunctor P).obj M)).f q
          (ιTensorObj P.X ((bimoduleHomModuleFunctor P).obj M).X i j q h (p ⊗ₜ[R] z))) =
      (i * j).negOnePow • z.val.v i q h p := by
  have hh := congrArg (fun f : P.X ⊗ ((bimoduleHomModuleFunctor P).obj M).X ⟶ M.X =>
      f.f q (ιTensorObj P.X ((bimoduleHomModuleFunctor P).obj M).X i j q h (p ⊗ₜ[R] z)))
    (bimoduleTensorHomAdjunction_counit_π P M)
  dsimp only [HomologicalComplex.comp_f] at hh
  erw [moduleHomEvaluation_apply (InternalBimodule.toLeftModule P) M i j q h p z] at hh
  exact hh

end DGAlgebra
