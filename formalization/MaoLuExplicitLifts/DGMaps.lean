import MaoLuExplicitLifts.HomogeneousMaps

namespace MaoLuExplicitLifts
open MaoLuDG MaoLuExt MaoLuResolution CategoryTheory HomologicalComplex MonoidalCategory
noncomputable section
variable {R : Type} [CommRing R]

theorem homogeneousHom_zDegree (f : PaperAlgebra R →ₐ[R] PaperAlgebra R)
    (hf : ∀ i, InDegree 1 (f (gen R i))) {q : ℤ} {x : PaperAlgebra R} (hx : ZDegree q x) :
    ZDegree q (f x) :=
  ⟨homogeneousHom_degree f hf hx.1, by intro h; rw [hx.2 h, map_zero]⟩

def homogeneousHomComponent (f : PaperAlgebra R →ₐ[R] PaperAlgebra R)
    (hf : ∀ i, InDegree 1 (f (gen R i))) (q : ℤ) : zAlgPiece R q →ₗ[R] zAlgPiece R q where
  toFun x := ⟨f x.val, homogeneousHom_zDegree f hf x.property⟩
  map_add' x y := Subtype.ext (map_add f x.val y.val)
  map_smul' r x := Subtype.ext (map_smul f r x.val)

def homogeneousDGComplexMap (D E : DGData R) (f : PaperAlgebra R →ₐ[R] PaperAlgebra R)
    (hf : ∀ i, InDegree 1 (f (gen R i))) (hd : ∀ x, E.d (f x) = f (D.d x)) :
    algebraComplex D ⟶ algebraComplex E where
  f q := ModuleCat.ofHom (homogeneousHomComponent f hf q)
  comm' i j h := by
    change i+1=j at h
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((algebraComplex E).d i (i+1) (homogeneousHomComponent f hf i x)).val =
      f (((algebraComplex D).d i (i+1) x).val)
    rw [algebraComplex_d, algebraComplex_d]
    exact hd x.val

theorem homogeneousDGComplexMap_unit (D E : DGData R) (f : PaperAlgebra R →ₐ[R] PaperAlgebra R)
    (hf : ∀ i, InDegree 1 (f (gen R i))) (hd : ∀ x, E.d (f x) = f (D.d x)) :
    algebraUnit D ≫ homogeneousDGComplexMap D E f hf hd = algebraUnit E := by
  apply HomologicalComplex.from_single_hom_ext
  apply (cancel_epi (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv).1
  change (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ≫
    ((algebraUnit D).f 0 ≫ (homogeneousDGComplexMap D E f hf hd).f 0) =
      (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ≫ (algebraUnit E).f 0
  rw [← Category.assoc, algebraUnit_component, algebraUnit_component]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact f.commutes c

theorem algebra_multiplication_tmul (D : DGData R) (i j q : ℤ) (h : i+j=q)
    (x : zAlgPiece R i) (y : zAlgPiece R j) :
    (algebraProduct D).multiplication.f q (MaoLuBimod.tmul (algebraComplex D) (algebraComplex D) i j q h x y) =
      algebraMul i j q h (x ⊗ₜ[R] y) :=
  congrArg (fun s : (algebraComplex D).X i ⊗ (algebraComplex D).X j ⟶ (algebraComplex D).X q => s (x ⊗ₜ[R] y))
    ((algebraProduct D).ι_multiplication i j q h)

theorem homogeneousDGComplexMap_mul (D E : DGData R) (f : PaperAlgebra R →ₐ[R] PaperAlgebra R)
    (hf : ∀ i, InDegree 1 (f (gen R i))) (hd : ∀ x, E.d (f x) = f (D.d x)) :
    (algebraProduct D).multiplication ≫ homogeneousDGComplexMap D E f hf hd =
      (homogeneousDGComplexMap D E f hf hd ⊗ₘ homogeneousDGComplexMap D E f hf hd) ≫
        (algebraProduct E).multiplication := by
  apply MaoLuBimod.tensor_hom_ext
  intro i j q h x y
  change (homogeneousDGComplexMap D E f hf hd).f q
    ((algebraProduct D).multiplication.f q (MaoLuBimod.tmul _ _ i j q h x y)) =
      (algebraProduct E).multiplication.f q
        ((homogeneousDGComplexMap D E f hf hd ⊗ₘ homogeneousDGComplexMap D E f hf hd).f q
          (MaoLuBimod.tmul _ _ i j q h x y))
  rw [algebra_multiplication_tmul, MaoLuBimod.tmul_map, algebra_multiplication_tmul]
  apply Subtype.ext
  exact map_mul f x.val y.val

def homogeneousDGMap (D E : DGData R) (f : PaperAlgebra R →ₐ[R] PaperAlgebra R)
    (hf : ∀ i, InDegree 1 (f (gen R i))) (hd : ∀ x, E.d (f x) = f (D.d x)) :
    dgAlgebra D ⟶ dgAlgebra E :=
  Mon_.Hom.mk' (homogeneousDGComplexMap D E f hf hd)
    (homogeneousDGComplexMap_unit D E f hf hd) (homogeneousDGComplexMap_mul D E f hf hd)

def homogeneousDGAutomorphism (D : DGData R) (e : PaperAlgebra R ≃ₐ[R] PaperAlgebra R)
    (he : ∀ i, InDegree 1 (e (gen R i))) (hi : ∀ i, InDegree 1 (e.symm (gen R i)))
    (hd : ∀ x, D.d (e x) = e (D.d x)) (hdi : ∀ x, D.d (e.symm x) = e.symm (D.d x)) :
    CategoryTheory.Aut (dgAlgebra D) where
  hom := homogeneousDGMap D D e.toAlgHom he hd
  inv := homogeneousDGMap D D e.symm.toAlgHom hi hdi
  hom_inv_id := by
    apply Mon_.Hom.ext
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact e.symm_apply_apply x.val
  inv_hom_id := by
    apply Mon_.Hom.ext
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact e.apply_symm_apply x.val

end
end MaoLuExplicitLifts
