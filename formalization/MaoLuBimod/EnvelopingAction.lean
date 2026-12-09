import MaoLuBimod.EnvelopingElements
import MaoLuBimod.OppositeModule

namespace MaoLuBimod
open CategoryTheory MonoidalCategory HomologicalComplex
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 1500000

def envelopingAction {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    (A.X ⊗ B.X) ⊗ M.X ⟶ M.X :=
  (α_ A.X B.X M.X).hom ≫ A.X ◁ rightAsLeftAction M ≫ M.actLeft

theorem envelopingAction_tmul_op {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j k p q : ℤ) (hp : i+j=p) (h : p+k=q) (a : A.X.X i) (b : B.X.X j) (m : M.X.X k) :
    (envelopingAction M).f q
      (tmul (A.X ⊗ B.X) M.X p k q h (tmul A.X B.X i j p hp a b) m)=
      leftElem M i (j+k) q (by omega) a (leftElem (opLeftBimod M) j k (j+k) rfl b m) := by
  simp only [envelopingAction,HomologicalComplex.comp_f,ModuleCat.comp_apply,
    tmul_assoc_hom',tmul_whiskerLeft,leftElem,opLeftBimod,DGAlgebra.InternalModule.toBimodObj,
    rightAsLeft,opposite_X]

theorem envelopingAction_assoc_pure {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j k l t q : ℤ) (h : i+j+(k+l)+t=q)
    (a : A.X.X i) (b : B.X.X j) (c : A.X.X k) (d : B.X.X l) (m : M.X.X t) :
    (envelopingAction M).f q
      (tmul (A.X ⊗ B.X) M.X (i+j+(k+l)) t q h
        (mulElem (enveloping A B) (i+j) (k+l) (i+j+(k+l)) rfl
          (tmul A.X B.X i j (i+j) rfl a b) (tmul A.X B.X k l (k+l) rfl c d)) m)=
      (envelopingAction M).f q
        (tmul (A.X ⊗ B.X) M.X (i+j) (k+l+t) q (by omega)
          (tmul A.X B.X i j (i+j) rfl a b)
          ((envelopingAction M).f (k+l+t)
            (tmul (A.X ⊗ B.X) M.X (k+l) t (k+l+t) rfl
              (tmul A.X B.X k l (k+l) rfl c d) m))) := by
  rw [enveloping_mulElem_op]
  simp only [tmul_units_left,module_map_units,envelopingAction_tmul_op]
  rw [opLeft_commute M j k (l+t) (k+l+t) (j+l+t) (j+(k+l+t))
    (by omega) (by omega) (by omega) b c (leftElem (opLeftBimod M) l t (l+t) rfl d m)]
  rw [leftElem_units_right]
  congr 1
  rw [← leftElem_assoc' (opLeftBimod M) j l t (j+l) (l+t) (j+l+t)
    rfl rfl (by omega) b d m]
  exact leftElem_assoc' M i k (j+l+t) (i+k) (j+(k+l+t)) q
    rfl (by omega) (by omega) a c
    (leftElem (opLeftBimod M) (j+l) t (j+l+t) rfl (mulElem (opposite B) j l (j+l) rfl b d) m)

theorem envelopingAction_assoc {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    μ[(enveloping A B).X] ▷ M.X ≫ envelopingAction M=
      (α_ (A.X ⊗ B.X) (A.X ⊗ B.X) M.X).hom ≫
        (A.X ⊗ B.X) ◁ envelopingAction M ≫ envelopingAction M := by
  change μ[(A ⊗ opposite B).X] ▷ M.X ≫ envelopingAction M=
    (α_ (A.X ⊗ B.X) (A.X ⊗ B.X) M.X).hom ≫
      (A.X ⊗ B.X) ◁ envelopingAction M ≫ envelopingAction M
  apply tensor3_hom_ext
  intro i j k q h x y m
  change (envelopingAction M).f q
      ((μ[(A ⊗ opposite B).X] ▷ M.X).f q
        (tmul ((A.X ⊗ B.X) ⊗ (A.X ⊗ B.X)) M.X (i+j) k q h
          (tmul (A.X ⊗ B.X) (A.X ⊗ B.X) i j (i+j) rfl x y) m))=_
  simp only [tensor_algebra_X,opposite_X,HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerRight,
    tmul_assoc_hom',tmul_whiskerLeft]
  change (envelopingAction M).f q
      (tmul (A.X ⊗ B.X) M.X (i+j) k q h
        (mulElem (enveloping A B) i j (i+j) rfl x y) m)=
    (envelopingAction M).f q
      (tmul (A.X ⊗ B.X) M.X i (j+k) q (by omega) x
        ((envelopingAction M).f (j+k) (tmul (A.X ⊗ B.X) M.X j k (j+k) rfl y m)))
  induction x using tensor_induction A.X B.X i with
  | h0 => simp only [mulElem,tmul_zero_left,map_zero]
  | ha x x' hx hx' => simp only [mulElem,tmul_add_left,map_add] at *; rw [hx,hx']
  | hs s x hx => simp only [mulElem,tmul_smul_left,map_smul] at *; rw [hx]
  | ht a b hab a' b' =>
    induction y using tensor_induction A.X B.X j with
    | h0 => simp only [mulElem,tmul_zero_left,tmul_zero_right,map_zero]
    | ha y y' hy hy' => simp only [mulElem,tmul_add_left,map_add,tmul_add_right] at *; rw [hy,hy']
    | hs s y hy => simp only [mulElem,tmul_smul_left,map_smul,tmul_smul_right] at *; rw [hy]
    | ht c d hcd c' d' =>
      have ei : i=a+b := hab.symm
      have ej : j=c+d := hcd.symm
      cases ei
      cases ej
      exact envelopingAction_assoc_pure M a b c d k q h a' b' c' d' m

theorem envelopingAction_tmul {A B : DGAlgebra.Algebra R} (M : Bimod A B)
    (i j k q : ℤ) (h : i+j+k=q) (a : A.X.X i) (b : B.X.X j) (m : M.X.X k) :
    (envelopingAction M).f q
      (tmul (A.X ⊗ B.X) M.X (i+j) k q h (tmul A.X B.X i j (i+j) rfl a b) m)=
      (j*k).negOnePow • leftElem M i (j+k) q (by omega) a
        (rightElem M k j (j+k) (by omega) m b) := by
  simp only [envelopingAction,HomologicalComplex.comp_f,ModuleCat.comp_apply,
    tmul_assoc_hom',tmul_whiskerLeft,rightAsLeft_tmul,tmul_units_right,module_map_units,leftElem]

theorem envelopingAction_unit {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    η[(enveloping A B).X] ▷ M.X ≫ envelopingAction M=(λ_ M.X).hom := by
  change ((λ_ (𝟙_ (DGAlgebra.Complex R))).inv ≫ (η[A.X] ⊗ₘ η[(opposite B).X])) ▷ M.X ≫
    (α_ A.X B.X M.X).hom ≫ A.X ◁ rightAsLeftAction M ≫ M.actLeft=_
  rw [opposite_one,comp_whiskerRight,Category.assoc]
  rw [tensorHom_def,comp_whiskerRight,Category.assoc]
  rw [reassoc_of% (associator_naturality_middle A.X η[B.X] M.X),
    reassoc_of% (associator_naturality_left η[A.X] (𝟙_ (DGAlgebra.Complex R)) M.X)]
  have hu : η[B.X] ▷ M.X ≫ rightAsLeftAction M=(λ_ M.X).hom := by
    simpa only [opposite_one] using rightAsLeft_unit M
  rw [← whiskerLeft_comp_assoc,hu]
  rw [← whisker_exchange_assoc,M.one_actLeft]
  monoidal_coherence

def toEnvelopingModule {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    DGAlgebra.LeftModule (enveloping A B) where
  X := M.X
  mod := {
    smul := envelopingAction M
    one_smul' := envelopingAction_unit M
    mul_smul' := envelopingAction_assoc M }

def toEnvelopingFunctor (A B : DGAlgebra.Algebra R) :
    Bimod A B ⥤ DGAlgebra.LeftModule (enveloping A B) where
  obj := toEnvelopingModule
  map {M N} f := Mod_.Hom.mk' f.hom (by
    change (α_ A.X B.X M.X).hom ≫ A.X ◁ rightAsLeftAction M ≫ M.actLeft ≫ f.hom=
      (A.X ⊗ B.X) ◁ f.hom ≫ (α_ A.X B.X N.X).hom ≫ A.X ◁ rightAsLeftAction N ≫ N.actLeft
    rw [f.left_act_hom,associator_naturality_right_assoc]
    have hf : rightAsLeftAction M ≫ f.hom=B.X ◁ f.hom ≫ rightAsLeftAction N :=
      IsMod_Hom.smul_hom (A:=(opposite B).X) (f:=((rightAsLeftFunctor A B).map f).hom)
    rw [← whiskerLeft_comp_assoc,hf,whiskerLeft_comp_assoc])
  map_id _ := Mod_.hom_ext _ _ rfl
  map_comp _ _ := Mod_.hom_ext _ _ rfl

end
end MaoLuBimod
