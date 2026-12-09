import DGAlgebra.ModuleLinear
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-! Explicit binary biproducts of strict DG modules. -/

universe u

open CategoryTheory MonoidalCategory Limits
open scoped Mon_Class Mod_Class

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleBiprod (M N : LeftModule A) : LeftModule A where
  X := M.X ⊞ N.X
  mod := {
    smul := biprod.lift
      ((A.X ◁ (biprod.fst : M.X ⊞ N.X ⟶ M.X)) ≫ actionMap M)
      ((A.X ◁ (biprod.snd : M.X ⊞ N.X ⟶ N.X)) ≫ actionMap N)
    one_smul' := by
      have hM : η ▷ M.X ≫ actionMap M = (λ_ M.X).hom :=
        Mod_Class.one_smul (M := A.X) M.X
      have hN : η ▷ N.X ≫ actionMap N = (λ_ N.X).hom :=
        Mod_Class.one_smul (M := A.X) N.X
      change η ▷ (M.X ⊞ N.X) ≫ biprod.lift _ _ = (λ_ (M.X ⊞ N.X)).hom
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst]
        rw [← whisker_exchange_assoc, hM, leftUnitor_naturality]
      · simp only [Category.assoc, biprod.lift_snd]
        rw [← whisker_exchange_assoc, hN, leftUnitor_naturality]
    mul_smul' := by
      have hM : μ ▷ M.X ≫ actionMap M =
          (α_ A.X A.X M.X).hom ≫ A.X ◁ actionMap M ≫ actionMap M :=
        Mod_Class.mul_smul (M := A.X) M.X
      have hN : μ ▷ N.X ≫ actionMap N =
          (α_ A.X A.X N.X).hom ≫ A.X ◁ actionMap N ≫ actionMap N :=
        Mod_Class.mul_smul (M := A.X) N.X
      change μ ▷ (M.X ⊞ N.X) ≫ biprod.lift _ _ =
        (α_ A.X A.X (M.X ⊞ N.X)).hom ≫ A.X ◁ biprod.lift _ _ ≫ biprod.lift _ _
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst]
        rw [← whiskerLeft_comp_assoc, biprod.lift_fst, whiskerLeft_comp,
          ← whisker_exchange_assoc, hM, associator_naturality_right_assoc]
        simp only [Category.assoc]
      · simp only [Category.assoc, biprod.lift_snd]
        rw [← whiskerLeft_comp_assoc, biprod.lift_snd, whiskerLeft_comp,
          ← whisker_exchange_assoc, hN, associator_naturality_right_assoc]
        simp only [Category.assoc] }

def moduleBiprodFst (M N : LeftModule A) : moduleBiprod M N ⟶ M := by
  letI : Mod_Class A.X (M.X ⊞ N.X) := (moduleBiprod M N).mod
  refine Mod_.Hom.mk' biprod.fst ?_
  change biprod.lift _ _ ≫ biprod.fst = _
  rw [biprod.lift_fst]
  rfl

def moduleBiprodSnd (M N : LeftModule A) : moduleBiprod M N ⟶ N := by
  letI : Mod_Class A.X (M.X ⊞ N.X) := (moduleBiprod M N).mod
  refine Mod_.Hom.mk' biprod.snd ?_
  change biprod.lift _ _ ≫ biprod.snd = _
  rw [biprod.lift_snd]
  rfl

def moduleBiprodInl (M N : LeftModule A) : M ⟶ moduleBiprod M N := by
  letI : Mod_Class A.X (M.X ⊞ N.X) := (moduleBiprod M N).mod
  refine Mod_.Hom.mk' biprod.inl ?_
  change actionMap M ≫ biprod.inl = A.X ◁ biprod.inl ≫ biprod.lift _ _
  apply biprod.hom_ext <;> simp [Category.assoc, ← whiskerLeft_comp_assoc]

def moduleBiprodInr (M N : LeftModule A) : N ⟶ moduleBiprod M N := by
  letI : Mod_Class A.X (M.X ⊞ N.X) := (moduleBiprod M N).mod
  refine Mod_.Hom.mk' biprod.inr ?_
  change actionMap N ≫ biprod.inr = A.X ◁ biprod.inr ≫ biprod.lift _ _
  apply biprod.hom_ext <;> simp [Category.assoc, ← whiskerLeft_comp_assoc]

@[simp] theorem moduleBiprodFst_hom (M N : LeftModule A) :
    (moduleBiprodFst M N).hom = (biprod.fst : M.X ⊞ N.X ⟶ M.X) := rfl

@[simp] theorem moduleBiprodSnd_hom (M N : LeftModule A) :
    (moduleBiprodSnd M N).hom = (biprod.snd : M.X ⊞ N.X ⟶ N.X) := rfl

@[simp] theorem moduleBiprodInl_hom (M N : LeftModule A) :
    (moduleBiprodInl M N).hom = (biprod.inl : M.X ⟶ M.X ⊞ N.X) := rfl

@[simp] theorem moduleBiprodInr_hom (M N : LeftModule A) :
    (moduleBiprodInr M N).hom = (biprod.inr : N.X ⟶ M.X ⊞ N.X) := rfl

def moduleBiprodLift {M N P : LeftModule A} (f : P ⟶ M) (g : P ⟶ N) : P ⟶ moduleBiprod M N :=
  f ≫ moduleBiprodInl M N + g ≫ moduleBiprodInr M N

def moduleBiprodDesc {M N P : LeftModule A} (f : M ⟶ P) (g : N ⟶ P) : moduleBiprod M N ⟶ P :=
  moduleBiprodFst M N ≫ f + moduleBiprodSnd M N ≫ g

@[simp]
theorem moduleBiprodLift_hom {M N P : LeftModule A} (f : P ⟶ M) (g : P ⟶ N) :
    (moduleBiprodLift f g).hom = biprod.lift f.hom g.hom := by
  change (f ≫ moduleBiprodInl M N + g ≫ moduleBiprodInr M N).hom = _
  simp only [leftModule_add_hom, Mod_.comp_hom', moduleBiprodInl_hom, moduleBiprodInr_hom]
  apply biprod.hom_ext <;> simp

@[simp]
theorem moduleBiprodDesc_hom {M N P : LeftModule A} (f : M ⟶ P) (g : N ⟶ P) :
    (moduleBiprodDesc f g).hom = biprod.desc f.hom g.hom := by
  change (moduleBiprodFst M N ≫ f + moduleBiprodSnd M N ≫ g).hom = _
  simp only [leftModule_add_hom, Mod_.comp_hom', moduleBiprodFst_hom, moduleBiprodSnd_hom]
  apply biprod.hom_ext' <;> simp

@[simp] theorem moduleBiprodInl_fst (M N : LeftModule A) :
    moduleBiprodInl M N ≫ moduleBiprodFst M N = 𝟙 M := by
  apply Mod_.hom_ext
  simp [Mod_.comp_hom']

@[simp] theorem moduleBiprodInl_snd (M N : LeftModule A) :
    moduleBiprodInl M N ≫ moduleBiprodSnd M N = 0 := by
  apply Mod_.hom_ext
  simp [Mod_.comp_hom']

@[simp] theorem moduleBiprodInr_fst (M N : LeftModule A) :
    moduleBiprodInr M N ≫ moduleBiprodFst M N = 0 := by
  apply Mod_.hom_ext
  simp [Mod_.comp_hom']

@[simp] theorem moduleBiprodInr_snd (M N : LeftModule A) :
    moduleBiprodInr M N ≫ moduleBiprodSnd M N = 𝟙 N := by
  apply Mod_.hom_ext
  simp [Mod_.comp_hom']

@[simp] theorem moduleBiprodLift_fst {M N P : LeftModule A} (f : P ⟶ M) (g : P ⟶ N) :
    moduleBiprodLift f g ≫ moduleBiprodFst M N = f := by
  apply Mod_.hom_ext
  simp [Mod_.comp_hom']

@[simp] theorem moduleBiprodLift_snd {M N P : LeftModule A} (f : P ⟶ M) (g : P ⟶ N) :
    moduleBiprodLift f g ≫ moduleBiprodSnd M N = g := by
  apply Mod_.hom_ext
  simp [Mod_.comp_hom']

@[simp] theorem moduleBiprodInl_desc {M N P : LeftModule A} (f : M ⟶ P) (g : N ⟶ P) :
    moduleBiprodInl M N ≫ moduleBiprodDesc f g = f := by
  apply Mod_.hom_ext
  simp [Mod_.comp_hom']

@[simp] theorem moduleBiprodInr_desc {M N P : LeftModule A} (f : M ⟶ P) (g : N ⟶ P) :
    moduleBiprodInr M N ≫ moduleBiprodDesc f g = g := by
  apply Mod_.hom_ext
  simp [Mod_.comp_hom']

theorem moduleBiprod_total (M N : LeftModule A) :
    moduleBiprodFst M N ≫ moduleBiprodInl M N +
      moduleBiprodSnd M N ≫ moduleBiprodInr M N = 𝟙 (moduleBiprod M N) := by
  apply Mod_.hom_ext
  simp only [leftModule_add_hom, Mod_.comp_hom', moduleBiprodFst_hom,
    moduleBiprodSnd_hom, moduleBiprodInl_hom, moduleBiprodInr_hom]
  exact biprod.total

def moduleBiprodBicone (M N : LeftModule A) : BinaryBicone M N where
  pt := moduleBiprod M N
  fst := moduleBiprodFst M N
  snd := moduleBiprodSnd M N
  inl := moduleBiprodInl M N
  inr := moduleBiprodInr M N
  inl_fst := moduleBiprodInl_fst M N
  inl_snd := moduleBiprodInl_snd M N
  inr_fst := moduleBiprodInr_fst M N
  inr_snd := moduleBiprodInr_snd M N

def moduleBiprodIsBilimit (M N : LeftModule A) : (moduleBiprodBicone M N).IsBilimit :=
  isBinaryBilimitOfTotal _ (moduleBiprod_total M N)

instance leftModuleHasBinaryBiproducts : HasBinaryBiproducts (LeftModule A) where
  has_binary_biproduct M N := HasBinaryBiproduct.mk
    ⟨moduleBiprodBicone M N, moduleBiprodIsBilimit M N⟩

end DGAlgebra
