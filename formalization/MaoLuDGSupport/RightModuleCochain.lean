import MaoLuDGSupport.RightModuleOpposite
import DGAlgebra.ModuleCochainComponents

universe u
set_option maxHeartbeats 1500000
open CategoryTheory MonoidalCategory HomologicalComplex BraidedCategory
open CochainComplex.HomComplex
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def rightActionComponent (M : RightModule A) (i j q : ℤ) (h : i + j = q) :
    M.X.X i ⊗ A.X.X j ⟶ M.X.X q :=
  ιTensorObj M.X A.X i j q h ≫ M.actRight.f q

theorem rightModuleToOpposite_actionComponent (M : RightModule A)
    (i j q : ℤ) (h : i + j = q) :
    actionComponent ((rightModuleToOpposite A).obj M) i j q h =
      (i * j).negOnePow • ((β_ (A.X.X i) (M.X.X j)).hom ≫
        rightActionComponent M j i q (by omega)) := by
  change ιTensorObj A.X M.X i j q h ≫
    ((complexKoszulBraidingHom A.X M.X).f q ≫ M.actRight.f q) = _
  rw [ι_complexKoszulBraidingHom_assoc, Linear.units_smul_comp]
  rfl

abbrev rightLinearCochains (M N : RightModule A) (n : ℤ) :=
  aLinearCochains ((rightModuleToOpposite A).obj M) ((rightModuleToOpposite A).obj N) n

theorem rightLinearCochain_component {M N : RightModule A} {n : ℤ}
    (f : rightLinearCochains M N n) (i j q : ℤ) (h : i + j + n = q) :
    rightActionComponent M i j (i + j) rfl ≫ f.val.v (i + j) q (by omega) =
      (f.val.v i (i + n) rfl ▷ A.X.X j) ≫
        rightActionComponent N (i + n) j q (by omega) := by
  apply (cancel_epi (β_ (A.X.X j) (M.X.X i)).hom).1
  have hc := (isALinear_iff_components f.val).1 f.property j i q (by omega)
  rw [rightModuleToOpposite_actionComponent, rightModuleToOpposite_actionComponent] at hc
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Category.assoc] at hc
  change (j * i).negOnePow • ((β_ (A.X.X j) (M.X.X i)).hom ≫
      rightActionComponent M i j (j + i) (by omega) ≫ f.val.v (j + i) q (by omega)) =
    ((n * j).negOnePow * (j * (i + n)).negOnePow) •
      ((A.X.X j ◁ f.val.v i (i + n) rfl) ≫
        (β_ (A.X.X j) (N.X.X (i + n))).hom ≫
          rightActionComponent N (i + n) j q (by omega)) at hc
  erw [braiding_naturality_right_assoc (A.X.X j) (f.val.v i (i + n) rfl)] at hc
  have hs : (n * j).negOnePow * (j * (i + n)).negOnePow = (j * i).negOnePow := by
    rw [mul_add, Int.negOnePow_add, mul_comm j n]
    rw [mul_left_comm, Int.units_mul_self, mul_one]
  rw [hs] at hc
  have he := (smul_left_cancel_iff (j * i).negOnePow).1 hc
  change (β_ (A.X.X j) (M.X.X i)).hom ≫
      rightActionComponent M i j (j + i) (by omega) ≫ f.val.v (j + i) q (by omega) =
    (β_ (A.X.X j) (M.X.X i)).hom ≫
      (f.val.v i (i + n) rfl ▷ A.X.X j) ≫
        rightActionComponent N (i + n) j q (by omega) at he
  convert he using 1
  let Φ (p : {p : ℤ // i + j = p}) : A.X.X j ⊗ M.X.X i ⟶ N.X.X q :=
    (β_ (A.X.X j) (M.X.X i)).hom ≫ rightActionComponent M i j p.val p.property ≫
      f.val.v p.val q (by have := p.property; omega)
  exact congrArg Φ (show (⟨i + j, rfl⟩ : {p : ℤ // i + j = p}) =
    ⟨j + i, by omega⟩ from Subtype.ext (add_comm i j))

end DGAlgebra
