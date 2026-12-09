import MaoLuKoszulEvaluation.Support.BimoduleTensorRightLinearity
import MaoLuKoszulEvaluation.Support.BimoduleHomRightActionEvaluation
import MaoLuKoszulEvaluation.Support.BimoduleTensorHomUnitCounitComponents

/-! The actual tensor-Hom counit is linear for the retained outer right action. -/

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B A C : Algebra R}

theorem bimoduleTensorHomCounit_rightLinear (P : Bimod B A) (M : Bimod B C) :
    (P.tensorBimod ((bimoduleHomDGFunctor P).bimoduleObj M)).actRight ≫
        ((bimoduleTensorHomAdjunction P).counit.app (InternalBimodule.toLeftModule M)).hom =
      (((bimoduleTensorHomAdjunction P).counit.app (InternalBimodule.toLeftModule M)).hom ▷ C.X) ≫ M.actRight := by
  let H := (bimoduleHomDGFunctor P).bimoduleObj M
  let ε : (P.tensorBimod H).X ⟶ M.X :=
    ((bimoduleTensorHomAdjunction P).counit.app (InternalBimodule.toLeftModule M)).hom
  apply (bimoduleTensor_rightLinear_iff_components P H M ε).2
  intro i j k q h p z c
  let w := z.val.v i (i + j) rfl p
  let L : M.X.X (i + j) →ₗ[R] M.X.X q :=
    (((M.actRight.f q).hom.comp (ιTensorObj M.X C.X (i + j) k q h).hom).comp
      ((TensorProduct.mk R (M.X.X (i + j)) (C.X.X k)).flip c))
  have hL : L ((i * j).negOnePow • w) = (i * j).negOnePow • L w :=
    L.toAddMonoidHom.map_zsmul w ((i * j).negOnePow : ℤ)
  dsimp only [ε, H]
  erw [bimoduleTensorHomAdjunction_counit_apply_π P (InternalBimodule.toLeftModule M)
      i (j + k) q (by omega) p
      (H.actRight.f (j + k) (ιTensorObj H.X C.X j k (j + k) rfl (z ⊗ₜ[R] c))),
    bimoduleTensorHomAdjunction_counit_apply_π P (InternalBimodule.toLeftModule M)
      i j (i + j) rfl p z]
  rw [bimoduleHom_actRight_evaluate P M k j c z i q (by omega) p]
  change (i * (j + k)).negOnePow • ((k * i).negOnePow • L w) = L ((i * j).negOnePow • w)
  rw [hL, smul_smul, ← Int.negOnePow_add]
  have hs : i * (j + k) + k * i = i * j + 2 * (i * k) := by ring
  rw [hs, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

end DGAlgebra
