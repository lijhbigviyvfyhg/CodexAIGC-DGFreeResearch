import MaoLuBimod.BimoduleElements
import DGAlgebra.ModuleRelativeTensorFunctor

namespace MaoLuBimod
open CategoryTheory MonoidalCategory HomologicalComplex
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def rightAsLeftAction {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    B.X ⊗ M.X ⟶ M.X := (β_ B.X M.X).hom ≫ M.actRight

theorem rightAsLeft_unit {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    η[(opposite B).X] ▷ M.X ≫ rightAsLeftAction M=(λ_ M.X).hom := by
  rw [opposite_one]
  change η[B.X] ▷ M.X ≫ (β_ B.X M.X).hom ≫ M.actRight=_
  rw [BraidedCategory.braiding_naturality_left_assoc,M.actRight_one,
    braiding_rightUnitor]

@[simp] theorem rightAsLeft_tmul {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j q : ℤ) (h : i+j=q) (b : B.X.X i) (m : M.X.X j) :
    (rightAsLeftAction M).f q (tmul B.X M.X i j q h b m)=
      (i*j).negOnePow • rightElem M j i q (by omega) m b := by
  change M.actRight.f q ((braidMap B.X M.X).f q (tmul B.X M.X i j q h b m))=_
  rw [braidMap_tmul,module_map_units]
  rfl

theorem rightAsLeft_assoc {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    μ[(opposite B).X] ▷ M.X ≫ rightAsLeftAction M=
      (α_ B.X B.X M.X).hom ≫ B.X ◁ rightAsLeftAction M ≫ rightAsLeftAction M := by
  apply tensor3_hom_ext
  intro i j k q h b c m
  simp only [opposite_X,HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerRight,
    tmul_assoc_hom',tmul_whiskerLeft]
  change (rightAsLeftAction M).f q
    (tmul B.X M.X (i+j) k q h (mulElem (opposite B) i j (i+j) rfl b c) m)=_
  rw [opposite_mulElem]
  simp only [tmul_units_left,module_map_units,rightAsLeft_tmul,
    rightElem_units_left,smul_smul]
  have hs : (i*j).negOnePow*((i+j)*k).negOnePow=
      (i*(j+k)).negOnePow*(j*k).negOnePow := by
    simp only [← Int.negOnePow_add]
    congr 1
    ring
  rw [hs]
  congr 1
  change rightElem M k (i+j) q (by omega) m (mulElem B j i (i+j) (by omega) c b)=
    rightElem M (j+k) i q (by omega) (rightElem M k j (j+k) (by omega) m c) b
  exact rightElem_assoc' M k j i (j+k) (i+j) q (by omega) (by omega) (by omega) m c b

def rightAsLeft {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    DGAlgebra.LeftModule (opposite B) where
  X := M.X
  mod := {
    smul := rightAsLeftAction M
    one_smul' := rightAsLeft_unit M
    mul_smul' := rightAsLeft_assoc M }

def opLeftBimod {A B : DGAlgebra.Algebra R} (M : Bimod A B) :=
  DGAlgebra.InternalModule.toBimodObj (opposite B) (rightAsLeft M)

theorem opLeftElem {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j q : ℤ) (h : i+j=q) (b : B.X.X i) (m : M.X.X j) :
    leftElem (opLeftBimod M) i j q h b m=(i*j).negOnePow • rightElem M j i q (by omega) m b :=
  rightAsLeft_tmul M i j q h b m

theorem opLeft_commute {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j k p s q : ℤ) (hp : j+k=p) (hs : i+k=s) (h : i+j+k=q)
    (b : B.X.X i) (a : A.X.X j) (m : M.X.X k) :
    leftElem (opLeftBimod M) i p q (by omega) b (leftElem M j k p hp a m)=
      (i*j).negOnePow • leftElem M j s q (by omega) a (leftElem (opLeftBimod M) i k s hs b m) := by
  rw [opLeftElem,opLeftElem,leftElem_units_right,smul_smul]
  have hs : (i*p).negOnePow=(i*j).negOnePow*(i*k).negOnePow := by
    rw [← hp,mul_add,Int.negOnePow_add]
  rw [hs]
  congr 1
  exact middleElem_assoc' M j k i p s q hp (by omega) (by omega) a m b

def rightAsLeftFunctor (A B : DGAlgebra.Algebra R) :
    Bimod A B ⥤ DGAlgebra.LeftModule (opposite B) where
  obj := rightAsLeft
  map f := Mod_.Hom.mk' f.hom (by
    change (β_ B.X _).hom ≫ _ ≫ f.hom = B.X ◁ f.hom ≫ (β_ B.X _).hom ≫ _
    rw [f.right_act_hom,BraidedCategory.braiding_naturality_right_assoc])
  map_id _ := Mod_.hom_ext _ _ rfl
  map_comp _ _ := Mod_.hom_ext _ _ rfl

@[simp] theorem rightAsLeft_map_hom (A B : DGAlgebra.Algebra R)
    {M N : Bimod A B} (f : M ⟶ N) : ((rightAsLeftFunctor A B).map f).hom=f.hom := rfl

theorem rightAsLeft_quasiIso_iff (A B : DGAlgebra.Algebra R)
    {M N : Bimod A B} (f : M ⟶ N) :
    DGAlgebra.IsQuasiIso ((rightAsLeftFunctor A B).map f) ↔ QuasiIso f.hom := Iff.rfl

end
end MaoLuBimod
