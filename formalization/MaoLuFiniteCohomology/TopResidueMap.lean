import MaoLuFiniteCohomology.OriginalTail

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex DGAlgebra MaoLuDG MaoLuExt MaoLuResolution
noncomputable section
attribute [local instance] Classical.propDecidable
variable {k : Type} [CommRing k] {D : DGData k}

theorem isModHom_of_homogeneous {A : DGAlgebra.Algebra k} {M N : LeftModule A}
    (f : M.X ⟶ N.X)
    (hf : ∀ i p q : ℤ, ∀ h : i + p = q, ∀ a : A.X.X i, ∀ x : M.X.X p,
      f.f q (homogeneousAction M i p q h a x) = homogeneousAction N i p q h a (f.f p x)) :
    IsMod_Hom A.X f := by
  apply (isModHom_iff_actionComponent f).2
  intro i p q h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a x
  simpa [homogeneousAction, TensorProduct.curry_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] using hf i p q h a x

theorem originalResidue_action_value (i p q : ℤ) (h : i + p = q)
    (a : (dgAlgebra D).X.X i) (v : (trivialModule D).X.X p) :
    (homogeneousAction (trivialModule D) i p q h a v).val = augmentation k a.val * v.val := by
  unfold homogeneousAction
  rw [trivial_actionComponent]
  change ((TensorProduct.lift (trivialActionLinear (R := k) i p q h)) (a ⊗ₜ[k] v)).val = _
  exact congrArg Subtype.val (TensorProduct.lift.tmul a v)

def topResidueLinear (M : LeftModule (dgAlgebra D)) (x : M.X.X 0) (q : ℤ) :
    (trivialModule D).X.X q →ₗ[k] M.X.X q := by
  by_cases h : q = 0
  · subst q
    exact LinearMap.smulRight (trivialPiece k 0).subtype x
  · exact 0

@[simp] theorem topResidueLinear_zero (M : LeftModule (dgAlgebra D)) (x : M.X.X 0)
    (v : (trivialModule D).X.X 0) : topResidueLinear M x 0 v = v.val • x := by
  simp only [topResidueLinear, dif_pos rfl, LinearMap.smulRight_apply]
  rfl

theorem topResidueLinear_ne (M : LeftModule (dgAlgebra D)) (x : M.X.X 0)
    {q : ℤ} (hq : q ≠ 0) : topResidueLinear M x q = 0 := by
  simp [topResidueLinear, hq]

def topResidueChain (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → CategoryTheory.Limits.IsZero (M.X.X q))
    (x : M.X.X 0) : (trivialModule D).X ⟶ M.X where
  f q := ModuleCat.ofHom (topResidueLinear M x q)
  comm' i j hij := by
    change ModuleCat.ofHom (topResidueLinear M x i) ≫ M.X.d i j =
      (MaoLuExt.trivialComplex k).d i j ≫ ModuleCat.ofHom (topResidueLinear M x j)
    rw [trivialComplex_d, zero_comp]
    by_cases hi : i = 0
    · subst i
      exact (hM j (by change 0 + 1 = j at hij; omega)).eq_of_tgt _ _
    · rw [topResidueLinear_ne M x hi]
      exact zero_comp

def topResidueMap (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → CategoryTheory.Limits.IsZero (M.X.X q))
    (x : M.X.X 0) : trivialModule D ⟶ M := by
  let f := topResidueChain M hM x
  letI : IsMod_Hom (dgAlgebra D).X f := isModHom_of_homogeneous f (by
    intro i p q h a v
    by_cases hp : p = 0
    · subst p
      by_cases hq0 : q = 0
      · subst q
        have hi0 : i = 0 := by omega
        subst i
        change topResidueLinear M x 0 (homogeneousAction (trivialModule D) 0 0 0 (by omega) a v) =
          homogeneousAction M 0 0 0 (by omega) a (topResidueLinear M x 0 v)
        rw [topResidueLinear_zero, topResidueLinear_zero,
          originalResidue_action_value, original_degreeZero_action, augmentation_eq_coeff, mul_smul]
      · by_cases hi : i < 0
        · rw [original_negative_zero hi a, map_zero, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
        · letI : Subsingleton (M.X.X q) := ModuleCat.isZero_iff_subsingleton.1 (hM q (by omega))
          exact Subsingleton.elim _ _
    · have hv : v = 0 := Subtype.ext (v.property hp)
      rw [hv, map_zero, map_zero, map_zero, map_zero])
  exact ⟨f⟩

@[simp] theorem topResidueMap_zero (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → CategoryTheory.Limits.IsZero (M.X.X q))
    (x : M.X.X 0) (v : (trivialModule D).X.X 0) :
    (topResidueMap M hM x).hom.f 0 v = v.val • x := topResidueLinear_zero M x v

end
end MaoLuFiniteCohomology

