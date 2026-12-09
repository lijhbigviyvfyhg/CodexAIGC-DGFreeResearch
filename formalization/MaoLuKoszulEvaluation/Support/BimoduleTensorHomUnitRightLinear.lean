import MaoLuKoszulEvaluation.Support.BimoduleTensorRightLinearity
import MaoLuKoszulEvaluation.Support.BimoduleHomRightActionEvaluation
import MaoLuKoszulEvaluation.Support.BimoduleTensorHomUnitCounitComponents

/-! The actual tensor-Hom unit retains the outer right action. -/

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B A C : Algebra R}

theorem bimoduleTensorHomUnit_rightLinear (P : Bimod B A) (N : Bimod A C) :
    N.actRight ≫ ((bimoduleTensorHomAdjunction P).unit.app (InternalBimodule.toLeftModule N)).hom =
      (((bimoduleTensorHomAdjunction P).unit.app (InternalBimodule.toLeftModule N)).hom ▷ C.X) ≫
        ((bimoduleHomDGFunctor P).bimoduleObj (P.tensorBimod N)).actRight := by
  let H := (bimoduleHomDGFunctor P).bimoduleObj (P.tensorBimod N)
  let η : N.X ⟶ H.X :=
    ((bimoduleTensorHomAdjunction P).unit.app (InternalBimodule.toLeftModule N)).hom
  apply (bimoduleRightLinear_iff_components η).2
  intro i j q h n c
  subst q
  apply Subtype.ext
  apply Cochain.ext
  intro s t hst
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  let π := bimoduleTensorπ P (InternalBimodule.toLeftModule N)
  let w := π.f (s + i) (ιTensorObj P.X N.X s i (s + i) rfl (p ⊗ₜ[R] n))
  let L : (P.tensorBimod N).X.X (s + i) →ₗ[R] (P.tensorBimod N).X.X t :=
    ((((P.tensorBimod N).actRight.f t).hom.comp
      (ιTensorObj (P.tensorBimod N).X C.X (s + i) j t (by omega)).hom).comp
      ((TensorProduct.mk R ((P.tensorBimod N).X.X (s + i)) (C.X.X j)).flip c))
  have hL : L ((i * s).negOnePow • w) = (i * s).negOnePow • L w :=
    L.toAddMonoidHom.map_zsmul w ((i * s).negOnePow : ℤ)
  have hπ : L w = π.f t (ιTensorObj P.X N.X s (i + j) t (by omega)
      (p ⊗ₜ[R] N.actRight.f (i + j) (ιTensorObj N.X C.X i j (i + j) rfl (n ⊗ₜ[R] c)))) :=
    bimoduleTensor_actRight_apply_π P N s i j (s + i) t rfl (by omega) p n c
  dsimp only [η, H]
  erw [bimoduleTensorHomAdjunction_unit_v P (InternalBimodule.toLeftModule N) (i + j)
      (N.actRight.f (i + j) (ιTensorObj N.X C.X i j (i + j) rfl (n ⊗ₜ[R] c))) s t hst p,
    bimoduleHom_actRight_evaluate P (P.tensorBimod N) j i c
      (((bimoduleTensorHomAdjunction P).unit.app (InternalBimodule.toLeftModule N)).hom.f i n) s t hst p,
    bimoduleTensorHomAdjunction_unit_v P (InternalBimodule.toLeftModule N) i n s (s + i) rfl p]
  change ((i + j) * s).negOnePow • (π.f t (ιTensorObj P.X N.X s (i + j) t (by omega)
      (p ⊗ₜ[R] N.actRight.f (i + j) (ιTensorObj N.X C.X i j (i + j) rfl (n ⊗ₜ[R] c))))) =
    (j * s).negOnePow • L ((i * s).negOnePow • w)
  rw [← hπ, hL, smul_smul]
  have hs : ((i + j) * s).negOnePow = (j * s).negOnePow * (i * s).negOnePow := by
    rw [← Int.negOnePow_add]
    congr 1
    ring
  rw [hs]

end DGAlgebra
