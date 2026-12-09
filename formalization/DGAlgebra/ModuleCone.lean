import DGAlgebra.GradedAction
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-! The signed A-action on mapping cones of strict DG module morphisms. -/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex
open scoped Mon_Class Mod_Class

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

def coneActionComponent (f : M ⟶ N) (i j q : ℤ) (h : i + j = q) :
    A.X.X i ⊗ (mappingCone f.hom).X j ⟶ (mappingCone f.hom).X q :=
  i.negOnePow • ((A.X.X i ◁ homotopyCofiber.fstX f.hom j (j + 1) rfl) ≫
    actionComponent M i (j + 1) (q + 1) (by omega) ≫
      homotopyCofiber.inlX f.hom (q + 1) q rfl) +
    (A.X.X i ◁ homotopyCofiber.sndX f.hom j) ≫ actionComponent N i j q h ≫
      homotopyCofiber.inrX f.hom q

@[reassoc]
theorem coneActionComponent_fst (f : M ⟶ N) (i j q : ℤ) (h : i + j = q) :
    coneActionComponent f i j q h ≫ homotopyCofiber.fstX f.hom q (q + 1) rfl =
      i.negOnePow • ((A.X.X i ◁ homotopyCofiber.fstX f.hom j (j + 1) rfl) ≫
        actionComponent M i (j + 1) (q + 1) (by omega)) := by
  simp [coneActionComponent, Preadditive.add_comp, Linear.units_smul_comp]

@[reassoc]
theorem coneActionComponent_snd (f : M ⟶ N) (i j q : ℤ) (h : i + j = q) :
    coneActionComponent f i j q h ≫ homotopyCofiber.sndX f.hom q =
      (A.X.X i ◁ homotopyCofiber.sndX f.hom j) ≫ actionComponent N i j q h := by
  simp [coneActionComponent, Preadditive.add_comp, Linear.units_smul_comp]

theorem coneActionComponent_unit (f : M ⟶ N) (j : ℤ) :
    (λ_ ((mappingCone f.hom).X j)).inv ≫
        (algebraUnitComponent A ▷ (mappingCone f.hom).X j) ≫
          coneActionComponent f 0 j j (zero_add j) = 𝟙 _ := by
  apply homotopyCofiber.ext_to_X f.hom j (j + 1) rfl
  · simp only [Category.assoc, coneActionComponent_fst, Int.negOnePow_zero,
      one_smul, Category.id_comp]
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
      actionComponent_unit A M (j + 1), Category.comp_id]
  · simp only [Category.assoc, coneActionComponent_snd, Category.id_comp]
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
      actionComponent_unit A N j, Category.comp_id]

theorem whiskerLeft_units_smul (X : ModuleCat.{u} R) {Y Z : ModuleCat.{u} R}
    (r : ℤˣ) (f : Y ⟶ Z) : X ◁ (r • f) = r • (X ◁ f) :=
  (tensorLeft X).map_units_smul r f

theorem whiskerLeft_neg_module (X : ModuleCat.{u} R) {Y Z : ModuleCat.{u} R}
    (f : Y ⟶ Z) : X ◁ (-f) = -(X ◁ f) :=
  (tensorLeft X).map_neg

theorem coneActionComponent_assoc (f : M ⟶ N) (i j k q : ℤ) (h : i + j + k = q) :
    (actionComponent (regularModule A) i j (i + j) rfl ▷ (mappingCone f.hom).X k) ≫
        coneActionComponent f (i + j) k q h =
      (α_ (A.X.X i) (A.X.X j) ((mappingCone f.hom).X k)).hom ≫
        (A.X.X i ◁ coneActionComponent f j k (j + k) rfl) ≫
          coneActionComponent f i (j + k) q (by omega) := by
  apply homotopyCofiber.ext_to_X f.hom q (q + 1) rfl
  · simp only [Category.assoc, coneActionComponent_fst, Linear.comp_units_smul]
    rw [← whiskerLeft_comp_assoc, coneActionComponent_fst, whiskerLeft_units_smul,
      Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]
    erw [← whisker_exchange_assoc]
    rw [actionComponent_assoc_middle A M i j (k + 1) (j + k + 1) (q + 1)
      (by omega) (by omega)]
    erw [associator_naturality_right_assoc]
    simp only [whiskerLeft_comp, Category.assoc, Int.negOnePow_add]
    rfl
  · simp only [Category.assoc, coneActionComponent_snd]
    rw [← whiskerLeft_comp_assoc, coneActionComponent_snd]
    erw [← whisker_exchange_assoc]
    rw [actionComponent_assoc A N i j k q h]
    erw [associator_naturality_right_assoc]
    rw [whiskerLeft_comp, Category.assoc]
    rfl

@[reassoc]
theorem cone_d_fst (f : M ⟶ N) (p q : ℤ) (h : p + 1 = q) :
    (mappingCone f.hom).d p q ≫ homotopyCofiber.fstX f.hom q (q + 1) rfl =
      -homotopyCofiber.fstX f.hom p q h ≫ M.X.d q (q + 1) :=
  homotopyCofiber.d_fstX f.hom p q (q + 1) h rfl

@[reassoc]
theorem cone_d_snd (f : M ⟶ N) (p q : ℤ) (h : p + 1 = q) :
    (mappingCone f.hom).d p q ≫ homotopyCofiber.sndX f.hom q =
      homotopyCofiber.fstX f.hom p q h ≫ f.hom.f q +
        homotopyCofiber.sndX f.hom p ≫ N.X.d p q :=
  homotopyCofiber.d_sndX f.hom p q h

set_option maxHeartbeats 1000000 in
theorem coneActionComponent_comm_d (f : M ⟶ N) (i j q : ℤ) (h : i + j + 1 = q) :
    coneActionComponent f i j (i + j) rfl ≫ (mappingCone f.hom).d (i + j) q =
      (A.X.d i (i + 1) ▷ (mappingCone f.hom).X j) ≫
          coneActionComponent f (i + 1) j q (by omega) +
        i.negOnePow • ((A.X.X i ◁ (mappingCone f.hom).d j (j + 1)) ≫
          coneActionComponent f i (j + 1) q (by omega)) := by
  subst q
  apply homotopyCofiber.ext_to_X f.hom (i + j + 1) (i + j + 1 + 1) rfl
  · simp only [Category.assoc, cone_d_fst, Preadditive.add_comp,
      Linear.units_smul_comp, Preadditive.comp_neg,
      coneActionComponent_fst, coneActionComponent_fst_assoc, Linear.comp_units_smul, smul_smul,
      Int.units_mul_self, one_smul]
    rw [← whiskerLeft_comp_assoc, cone_d_fst f j (j + 1) rfl, whiskerLeft_neg_module,
      Preadditive.neg_comp]
    erw [← whisker_exchange_assoc (A.X.d i (i + 1))
      (homotopyCofiber.fstX f.hom j (j + 1) rfl)]
    rw [actionComponent_comm_d_indices M i (j + 1) (i + j + 1) (i + j + 1 + 1)
      (by omega) rfl]
    simp [Preadditive.comp_add, Linear.comp_units_smul, smul_add, smul_smul,
      Int.units_mul_self, Int.negOnePow_succ, Units.neg_smul, Category.assoc,
      whiskerLeft_comp]
    abel
  · simp only [Category.assoc, cone_d_snd, Preadditive.add_comp,
      Preadditive.comp_add, Linear.units_smul_comp, coneActionComponent_fst_assoc,
      coneActionComponent_snd, coneActionComponent_snd_assoc]
    have hf := (isModHom_iff_actionComponent f.hom).1 inferInstance
      i (j + 1) (i + j + 1) (by omega)
    rw [hf, actionComponent_comm_d N i j (i + j + 1) rfl]
    conv_rhs => rw [← whiskerLeft_comp_assoc, cone_d_snd f j (j + 1) rfl]
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
    erw [← whisker_exchange_assoc (A.X.d i (i + 1)) (homotopyCofiber.sndX f.hom j)]
    simp only [whiskerLeft_comp, Category.assoc, Preadditive.comp_add,
      Linear.comp_units_smul, smul_add]
    abel

def moduleConeAction (f : M ⟶ N) : GradedAction A (mappingCone f.hom) where
  component := coneActionComponent f
  comm_d := coneActionComponent_comm_d f
  unit_smul := coneActionComponent_unit f
  mul_smul := coneActionComponent_assoc f

def moduleCone (f : M ⟶ N) : LeftModule A := (moduleConeAction f).toModule

end DGAlgebra
