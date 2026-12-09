import MaoLuDGSupport.RelativeTensorComponents
import DGAlgebra.TensorLeftCochain

universe u
set_option maxHeartbeats 1500000
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem relativeTensorRightCochain_balanced {M M' : RightModule A}
    (N : LeftModule A) {n : ℤ} (f : rightLinearCochains M M' n) :
    IsRelativeTensorBalanced M N ((tensorRightCochain f.val N.X).comp
      (Cochain.ofHom (relativeTensorπ M' N)) (add_zero n)) := by
  apply isRelativeTensorBalanced_of_components M N
  intro i j k q h
  simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  rw [ι_tensorRightCochain_v_assoc _ _ (i + j) k (i + j + k) q ((i + n) + j)
    rfl h (by omega)]
  rw [← comp_whiskerRight_assoc, rightLinearCochain_component f i j ((i + n) + j) (by omega),
    comp_whiskerRight, Category.assoc]
  erw [relativeTensor_balanced_components M' N (i + n) j k q (by omega)]
  erw [associator_naturality_left_assoc (f.val.v i (i + n) rfl) (A.X.X j) (N.X.X k)]
  erw [← whisker_exchange_assoc (f.val.v i (i + n) rfl)
    (actionComponent N j k (j + k) rfl)]
  rw [ι_tensorRightCochain_v_assoc _ _ i (j + k) (i + j + k) q (i + n)
    (by omega) h rfl]
  rfl

theorem relativeTensorLeftCochain_balanced (M : RightModule A)
    {N N' : LeftModule A} {n : ℤ} (g : aLinearCochains N N' n) :
    IsRelativeTensorBalanced M N ((tensorLeftCochain M.X g.val).comp
      (Cochain.ofHom (relativeTensorπ M N')) (add_zero n)) := by
  apply isRelativeTensorBalanced_of_components M N
  intro i j k q h
  simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  rw [ι_tensorLeftCochain_v_assoc M.X _ (i + j) k (i + j + k) q (k + n) rfl h rfl,
    ι_tensorLeftCochain_v_assoc M.X _ i (j + k) (i + j + k) q (j + (k + n))
      (by omega) h (by omega)]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc]
  rw [← whiskerLeft_comp_assoc]
  have hg := (isALinear_iff_components g.val).1 g.property j k (j + (k + n)) (by omega)
  rw [hg, units_smul_whiskerLeft, whiskerLeft_comp]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, smul_smul, Category.assoc]
  have hs : (n * (i + j)).negOnePow = (n * i).negOnePow * (n * j).negOnePow := by
    rw [mul_add, Int.negOnePow_add]
  rw [hs]
  congr 1
  have hb := congrArg (fun t => ((M.X.X i ⊗ A.X.X j) ◁ g.val.v k (k + n) rfl) ≫ t)
    (relativeTensor_balanced_components M N' i j (k + n) q (by omega))
  dsimp only at hb
  rw [whisker_exchange_assoc, associator_naturality_right_assoc] at hb
  exact hb

end DGAlgebra
