import MaoLuScalarSupport.ModuleTensorHomAdjunction
import MaoLuDGSupport.ComplexClosed

universe u
open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

theorem complexLeftCurry_eq_curry {M T N : Complex.{u,u} R} (f : M ⊗ T ⟶ N) :
    complexLeftCurry f = MonoidalClosed.curry f := by
  change _ = (((complexTensorRightHomAdjunction M).ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight M).symm).homEquiv T N) f
  dsimp only [Adjunction.ofNatIsoLeft]
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change complexLeftCurry f = (complexTensorRightHomAdjunction M).homEquiv T N
    ((β_ T M).hom ≫ f)
  rw [complexTensorRightHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

theorem complexLeftUncurry_eq_uncurry {M T N : Complex.{u,u} R}
    (g : T ⟶ linearHomComplex M N) :
    complexLeftUncurry g = MonoidalClosed.uncurry g := by
  apply MonoidalClosed.curry_injective
  rw [← complexLeftCurry_eq_curry, complexLeftCurry_uncurry, MonoidalClosed.curry_uncurry]

theorem complexClosed_evaluation (M N : Complex.{u,u} R) :
    (ihom.ev M).app N = (β_ M (linearHomComplex M N)).hom ≫ complexEvaluation M N := by
  rw [← MonoidalClosed.uncurry_id_eq_ev, ← complexLeftUncurry_eq_uncurry]
  change (β_ M (linearHomComplex M N)).hom ≫
    ((𝟙 (linearHomComplex M N) ▷ M) ≫ complexEvaluation M N) = _
  rw [id_whiskerRight, Category.id_comp]

theorem complexComposition_uncurry (M N P : Complex.{u,u} R) {S T : Complex.{u,u} R}
    (f : S ⟶ linearHomComplex M N) (g : T ⟶ linearHomComplex N P) :
    MonoidalClosed.uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp M N P) =
      (α_ M S T).inv ≫ (MonoidalClosed.uncurry f ▷ T) ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry]
  simp only [MonoidalClosed.uncurry_eq, MonoidalClosed.compTranspose_eq, tensorHom_def,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  change M ◁ (f ▷ T) ≫ M ◁ (linearHomComplex M N ◁ g) ≫
    (α_ M (linearHomComplex M N) (linearHomComplex N P)).inv ≫
    (ihom.ev M).app N ▷ linearHomComplex N P ≫ (ihom.ev N).app P = _
  rw [associator_inv_naturality_right_assoc M (linearHomComplex M N) g,
    associator_inv_naturality_middle_assoc M f T, whisker_exchange_assoc]
  rfl

end DGAlgebra
