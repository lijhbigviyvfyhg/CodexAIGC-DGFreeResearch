import DGAlgebra.ModuleHomFunctor
import MaoLuDGSupport.ComplexTensorTripleExt

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

theorem restrictScalars_actionComponent (u : A ⟶ B) (M : LeftModule B)
    (i p q : ℤ) (h : i + p = q) :
    actionComponent ((restrictScalars u).obj M) i p q h =
      (u.hom.f i ▷ M.X.X p) ≫ actionComponent M i p q h := by
  change ιTensorObj A.X M.X i p q h ≫ ((u.hom ▷ M.X).f q ≫ (actionMap M).f q) = _
  rw [ιTensorObj_whiskerRight_f_assoc]
  rfl

theorem restrictScalars_actionCochain (u : A ⟶ B) (M : LeftModule B)
    (i : ℤ) (a : A.X.X i) :
    actionCochain ((restrictScalars u).obj M) i a = actionCochain M i (u.hom.f i a) := by
  apply Cochain.ext
  intro p q hpq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  have h := congrArg (fun t : A.X.X i ⊗ M.X.X p ⟶ M.X.X q => t (a ⊗ₜ[R] m))
    (restrictScalars_actionComponent u M i p q (by omega))
  simpa only [actionCochain, Cochain.mk_v, homogeneousAction, TensorProduct.curry_apply,
    ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply] using h

theorem IsALinear.restrictScalars (u : A ⟶ B) {M N : LeftModule B} {n : ℤ}
    {s : Cochain M.X N.X n} (hs : IsALinear s) :
    IsALinear (M := (restrictScalars u).obj M) (N := (restrictScalars u).obj N) s := by
  intro i t h a
  rw [restrictScalars_actionCochain, restrictScalars_actionCochain]
  exact hs i t h (u.hom.f i a)

def restrictScalarsCochainLinearMap (u : A ⟶ B) (M N : LeftModule B) (n : ℤ) :
    aLinearCochains M N n →ₗ[R]
      aLinearCochains ((restrictScalars u).obj M) ((restrictScalars u).obj N) n where
  toFun s := ⟨s.val, s.property.restrictScalars u⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def restrictScalarsHomComplex (u : A ⟶ B) (M N : LeftModule B) :
    moduleHomComplex M N ⟶ moduleHomComplex ((restrictScalars u).obj M) ((restrictScalars u).obj N) where
  f n := ModuleCat.ofHom (restrictScalarsCochainLinearMap u M N n)
  comm' _ _ _ := rfl

theorem ModuleHomotopic.restrictScalars (u : A ⟶ B) {M N : LeftModule B}
    {f g : M ⟶ N} (h : ModuleHomotopic f g) :
    ModuleHomotopic ((restrictScalars u).map f) ((restrictScalars u).map g) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨restrictScalarsCochainLinearMap u M N (-1) s, hs⟩

end DGAlgebra
