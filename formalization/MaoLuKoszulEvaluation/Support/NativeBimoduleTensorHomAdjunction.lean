import MaoLuKoszulEvaluation.Support.NativeBimoduleTensorHomCounit

universe u
open CategoryTheory MonoidalCategory HomologicalComplex Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B A C : Algebra R}

theorem nativeBimoduleTensorHom_leftTriangle (P : Bimod B A) (N : Bimod A C) :
    Bimod.whiskerLeft P (nativeBimoduleTensorHomUnitApp P N) ≫
      nativeBimoduleTensorHomCounitApp P (P.tensorBimod N) = 𝟙 _ := by
  apply Bimod.hom_ext
  apply coequalizer.hom_ext
  change bimoduleTensorπ P (InternalBimodule.toLeftModule N) ≫
      ((Bimod.whiskerLeft P (nativeBimoduleTensorHomUnitApp P N)).hom ≫
        (nativeBimoduleTensorHomCounitApp P (P.tensorBimod N)).hom) =
    bimoduleTensorπ P (InternalBimodule.toLeftModule N) ≫ 𝟙 _
  rw [← Category.assoc]
  have hp := balancedTensorWhiskerLeft_π P (nativeBimoduleTensorHomUnitApp P N)
  erw [hp]
  rw [Category.assoc, Category.comp_id]
  apply HomologicalComplex.Hom.ext
  funext q
  apply mapBifunctor.hom_ext (K₁ := P.X) (K₂ := N.X)
    (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
  intro i j hij
  change i + j = q at hij
  rw [HomologicalComplex.comp_f, ιTensorObj_whiskerLeft_f_assoc]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro p n
  change ((bimoduleTensorHomAdjunction P).counit.app
      (InternalBimodule.toLeftModule (P.tensorBimod N))).hom.f q
    ((bimoduleTensorπ P ((bimoduleHomModuleFunctor P).obj
      (InternalBimodule.toLeftModule (P.tensorBimod N)))).f q
        (ιTensorObj P.X _ i j q hij
          (p ⊗ₜ[R] (((bimoduleTensorHomAdjunction P).unit.app
            (InternalBimodule.toLeftModule N)).hom.f j n)))) =
      (bimoduleTensorπ P (InternalBimodule.toLeftModule N)).f q
        (ιTensorObj P.X N.X i j q hij (p ⊗ₜ[R] n))
  erw [bimoduleTensorHomAdjunction_counit_apply_π,
    bimoduleTensorHomAdjunction_unit_v]
  rw [smul_smul, ← Int.negOnePow_add]
  have hs : i * j + j * i = 2 * (i * j) := by ring
  rw [hs, Int.negOnePow_two_mul, one_smul]
  rfl

theorem nativeBimoduleTensorHom_rightTriangle (P : Bimod B A) (M : Bimod B C) :
    nativeBimoduleTensorHomUnitApp P ((bimoduleHomDGFunctor P).bimoduleObj M) ≫
      (bimoduleHomDGFunctor P).bimoduleMap (nativeBimoduleTensorHomCounitApp P M) = 𝟙 _ := by
  apply Bimod.hom_ext
  have hcomp := congrArg
      (fun (k : ((bimoduleHomDGFunctor P).bimoduleObj
          (P.tensorBimod ((bimoduleHomDGFunctor P).bimoduleObj M))).X ⟶
            ((bimoduleHomDGFunctor P).bimoduleObj M).X) =>
        (nativeBimoduleTensorHomUnitApp P ((bimoduleHomDGFunctor P).bimoduleObj M)).hom ≫ k)
      (nativeBimoduleTensorHomCounitImage_hom (C := C) P M)
  exact hcomp.trans (congrArg Mod_.Hom.hom
    ((bimoduleTensorHomAdjunction P).right_triangle_components (InternalBimodule.toLeftModule M)))

def nativeBimoduleTensorHomAdjunction (P : Bimod B A) (C : Algebra R) :
    InternalBimodule.tensorLeft P ⊣ (bimoduleHomDGFunctor P).bimoduleFunctor C where
  unit := nativeBimoduleTensorHomUnit P C
  counit := nativeBimoduleTensorHomCounit P C
  left_triangle_components N := nativeBimoduleTensorHom_leftTriangle (C := C) P N
  right_triangle_components M := nativeBimoduleTensorHom_rightTriangle (C := C) P M

end DGAlgebra
