import DGAlgebra.Modules
import DGAlgebra.HomComplex

/-!
# The signed A-linear Hom complex of DG modules

The objects here are the actual internal DG modules from `Modules.lean`,
for an arbitrary (possibly noncommutative) DG algebra. The homogeneous
action is extracted from the summands of the genuine tensor product.
-/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

/-- The action, as a morphism of cochain complexes. -/
abbrev actionMap (M : LeftModule A) : A.X ⊗ M.X ⟶ M.X :=
  Mod_Class.smul (M := A.X) (X := M.X)

/-- The action restricted to a homogeneous tensor summand. -/
def actionComponent (M : LeftModule A) (i p q : ℤ) (h : i + p = q) :
    A.X.X i ⊗ M.X.X p ⟶ M.X.X q :=
  ιTensorObj A.X M.X i p q h ≫ (actionMap M).f q

/-- The bilinear homogeneous action. -/
def homogeneousAction (M : LeftModule A) (i p q : ℤ) (h : i + p = q) :
    A.X.X i →ₗ[R] M.X.X p →ₗ[R] M.X.X q :=
  TensorProduct.curry (actionComponent M i p q h).hom

/-- Action by a homogeneous algebra element, regarded as a cochain. -/
def actionCochain (M : LeftModule A) (i : ℤ) (a : A.X.X i) : Cochain M.X M.X i :=
  Cochain.mk fun p q h => ModuleCat.ofHom (homogeneousAction M i p q (by omega) a)

/-- The graded Leibniz rule for the actual module action. -/
theorem actionComponent_comm_d (M : LeftModule A) (i p q : ℤ) (h : i + p + 1 = q) :
    actionComponent M i p (i + p) rfl ≫ M.X.d (i + p) q =
      (A.X.d i (i + 1) ▷ M.X.X p) ≫
        actionComponent M (i + 1) p q (by omega) +
      i.negOnePow • ((A.X.X i ◁ M.X.d p (p + 1)) ≫
        actionComponent M i (p + 1) q (by omega)) := by
  have hd := (actionMap M).comm (i + p) q
  unfold actionComponent
  rw [Category.assoc, hd, ← Category.assoc]
  change (ιTensorObj A.X M.X i p (i + p) rfl ≫
    (mapBifunctor A.X M.X (curriedTensor (ModuleCat R)) (ComplexShape.up ℤ)).d
      (i + p) q) ≫ (actionMap M).f q = _
  rw [mapBifunctor.d_eq,
    Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    Preadditive.add_comp,
    mapBifunctor.d₁_eq A.X M.X (curriedTensor (ModuleCat R))
      (ComplexShape.up ℤ) (i₁ := i) (i₁' := i + 1) (by simp) p q
        (by change (i + 1) + p = q; omega),
    mapBifunctor.d₂_eq A.X M.X (curriedTensor (ModuleCat R))
      (ComplexShape.up ℤ) i (i₂ := p) (i₂' := p + 1) (by simp) q
        (by change i + (p + 1) = q; omega)]
  simp

/-- The graded module Leibniz rule, evaluated on homogeneous elements. -/
theorem homogeneousAction_comm_d (M : LeftModule A) (i p q : ℤ)
    (h : i + p + 1 = q) (a : A.X.X i) (m : M.X.X p) :
    M.X.d (i + p) q (homogeneousAction M i p (i + p) rfl a m) =
      homogeneousAction M (i + 1) p q (by omega) (A.X.d i (i + 1) a) m +
      i.negOnePow • homogeneousAction M i (p + 1) q (by omega) a (M.X.d p (p + 1) m) := by
  have hd := congrArg (fun f : A.X.X i ⊗ M.X.X p ⟶ M.X.X q => f (a ⊗ₜ[R] m))
    (actionComponent_comm_d M i p q h)
  simpa [homogeneousAction, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] using hd

/-- Action by the differential of a equals the Hom differential of action by a. -/
theorem actionCochain_δ (M : LeftModule A) (i : ℤ) (a : A.X.X i) :
    δ i (i + 1) (actionCochain M i a) =
      actionCochain M (i + 1) (A.X.d i (i + 1) a) := by
  ext p q hpq m
  rw [δ_v i (i + 1) rfl _ p q hpq (i + p) (p + 1) (by omega) rfl]
  simp only [actionCochain, Cochain.mk_v, ModuleCat.hom_add, ModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  rw [homogeneousAction_comm_d M i p q (by omega)]
  simp [Int.negOnePow_succ]

/-- A degree-n map is A-linear with the sign `(-1)^(n*i)` on degree-i scalars.
The result degree is explicit to avoid implicit transports of graded maps. -/
def IsALinear {M N : LeftModule A} {n : ℤ} (f : Cochain M.X N.X n) : Prop :=
  ∀ (i t : ℤ) (h : i + n = t) (a : A.X.X i),
    (actionCochain M i a).comp f h =
      (n * i).negOnePow • f.comp (actionCochain N i a) (by omega)

/-- Homogeneous A-linear maps form an actual base-ring submodule. -/
def aLinearCochains (M N : LeftModule A) (n : ℤ) : Submodule R (Cochain M.X N.X n) where
  carrier := IsALinear
  zero_mem' := by intro i t h a; simp
  add_mem' := by
    intro f g hf hg i t h a
    simp only [Cochain.comp_add, Cochain.add_comp, hf i t h a, hg i t h a, smul_add]
  smul_mem' := by
    intro r f hf i t h a
    simp only [Cochain.comp_smul, Cochain.smul_comp, hf i t h a]
    exact smul_comm _ _ _

/-- The signed Hom differential preserves A-linearity. -/
theorem isALinear_δ {M N : LeftModule A} {n : ℤ} {f : Cochain M.X N.X n}
    (hf : IsALinear f) : IsALinear (δ n (n + 1) f) := by
  intro i t hit a
  have h := congrArg (δ (i + n) t) (hf i (i + n) rfl a)
  rw [δ_comp _ _ rfl (i + 1) (n + 1) t (by omega) rfl rfl,
    δ_units_smul,
    δ_comp _ _ (by omega) (n + 1) (i + 1) t (by omega) rfl rfl,
    actionCochain_δ, actionCochain_δ] at h
  rw [hf (i + 1) t (by omega) (A.X.d i (i + 1) a), smul_smul,
    smul_add, smul_smul] at h
  have hsign₁ : n.negOnePow * (n * (i + 1)).negOnePow = (n * i).negOnePow := by
    rw [mul_add, mul_one, Int.negOnePow_add,
      mul_comm (n * i).negOnePow n.negOnePow, ← mul_assoc,
      Int.units_mul_self, one_mul]
  have hsign₂ : (n * i).negOnePow * i.negOnePow = ((n + 1) * i).negOnePow := by
    rw [add_mul, one_mul, Int.negOnePow_add]
  rw [hsign₁, hsign₂] at h
  exact add_right_cancel (h.trans (add_comm _ _))

/-- Composition of homogeneous A-linear maps is A-linear. -/
theorem isALinear_comp {M N P : LeftModule A} {n m k : ℤ}
    {f : Cochain M.X N.X n} {g : Cochain N.X P.X m}
    (hf : IsALinear f) (hg : IsALinear g) (hnm : n + m = k) :
    IsALinear (f.comp g hnm) := by
  intro i t hit a
  rw [← Cochain.comp_assoc _ _ _ rfl hnm (by omega), hf i (i + n) rfl a,
    Cochain.units_smul_comp,
    Cochain.comp_assoc _ _ _ (by omega) rfl (by omega),
    hg i (i + m) rfl a, Cochain.comp_units_smul, smul_smul,
    ← Cochain.comp_assoc _ _ _ hnm (by omega) (by omega)]
  have hsign : (n * i).negOnePow * (m * i).negOnePow = (k * i).negOnePow := by
    rw [← Int.negOnePow_add, ← add_mul, hnm]
  rw [hsign]

/-- The Hom differential restricted to the A-linear submodules. -/
def moduleHomDifferential (M N : LeftModule A) (n m : ℤ) :
    aLinearCochains M N n →ₗ[R] aLinearCochains M N m where
  toFun f := ⟨δ n m f, by
    by_cases h : n + 1 = m
    · subst m; exact isALinear_δ f.property
    · rw [δ_shape n m h]; exact (aLinearCochains M N m).zero_mem⟩
  map_add' f g := by
    apply Subtype.ext
    exact δ_add n m (f : Cochain M.X N.X n) (g : Cochain M.X N.X n)
  map_smul' r f := by
    apply Subtype.ext
    exact (δ_hom R M.X N.X n m).map_smul r (f : Cochain M.X N.X n)

/-- The genuine signed A-linear Hom complex of two DG modules. -/
def moduleHomComplex (M N : LeftModule A) : CochainComplex (ModuleCat R) ℤ where
  X n := ModuleCat.of R (aLinearCochains M N n)
  d n m := ModuleCat.ofHom (moduleHomDifferential M N n m)
  shape n m h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change δ n m (f : aLinearCochains M N n).val = 0
    exact δ_shape (F := M.X) (G := N.X) n m h _
  d_comp_d' n m k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change δ m k (δ n m (f : aLinearCochains M N n).val) = 0
    exact δ_δ n m k _

/-- Composition, with its A-linearity proof retained. -/
def moduleCochainComp {M N P : LeftModule A} {n m k : ℤ}
    (f : aLinearCochains M N n) (g : aLinearCochains N P m) (h : n + m = k) :
    aLinearCochains M P k :=
  ⟨f.val.comp g.val h, isALinear_comp f.property g.property h⟩

/-- The DG Leibniz rule on the A-linear Hom complexes themselves. -/
theorem moduleCochainComp_δ {M N P : LeftModule A} {n m k : ℤ}
    (f : aLinearCochains M N n) (g : aLinearCochains N P m) (h : n + m = k) :
    moduleHomDifferential M P k (k + 1) (moduleCochainComp f g h) =
      moduleCochainComp f (moduleHomDifferential N P m (m + 1) g) (by omega) +
      m.negOnePow • moduleCochainComp (moduleHomDifferential M N n (n + 1) f) g
        (by omega) := by
  apply Subtype.ext
  exact δ_comp f.val g.val h (n + 1) (m + 1) (k + 1) rfl rfl rfl

theorem moduleCochainComp_assoc {M N P Q : LeftModule A}
    {n m l nm ml nml : ℤ} (f : aLinearCochains M N n)
    (g : aLinearCochains N P m) (h : aLinearCochains P Q l)
    (hnm : n + m = nm) (hml : m + l = ml) (hnml : n + m + l = nml) :
    moduleCochainComp (k := nml) (moduleCochainComp f g hnm) h (by omega) =
      moduleCochainComp (k := nml) f (moduleCochainComp g h hml) (by omega) := by
  apply Subtype.ext
  exact Cochain.comp_assoc f.val g.val h.val hnm hml hnml

end DGAlgebra
