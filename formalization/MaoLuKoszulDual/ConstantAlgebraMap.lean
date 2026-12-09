import MaoLuKoszulDual.GradedProductHom

namespace MaoLuKoszulDual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuExt Limits
noncomputable section
variable {R S T : Type} [CommRing R] [Ring S] [Ring T] [Algebra R S] [Algebra R T]

def constantMap (f : S →ₐ[R] T) : constantComplex (R:=R) S ⟶ constantComplex (R:=R) T where
  f q := ModuleCat.ofHom {
    toFun x := ⟨f x.val,by intro hq; rw [x.property hq,map_zero]⟩
    map_add' _ _ := Subtype.ext (map_add _ _ _)
    map_smul' r x := Subtype.ext (map_smul _ _ _) }
  comm' p q _ := by simp only [constantComplex_d,comp_zero,zero_comp]

theorem constantMap_unit (f : S →ₐ[R] T) : constantUnit (R:=R) S ≫ constantMap f=constantUnit T := by
  apply from_single_hom_ext
  apply (cancel_epi (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv).1
  rw [HomologicalComplex.comp_f,← Category.assoc,constantUnit_component,constantUnit_component]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  exact Subtype.ext (f.commutes r)

def constantProductHom (f : S →ₐ[R] T) :
    GradedProductHom (constantProduct (R:=R) S) (constantProduct (R:=R) T) where
  hom := constantMap f
  unit := constantMap_unit f
  component i j q h := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    exact Subtype.ext (f.map_mul x.val y.val)

def constantAlgebraMap (f : S →ₐ[R] T) : constantAlgebra (R:=R) S ⟶ constantAlgebra (R:=R) T :=
  (constantProductHom f).toAlgebraHom

def constantMapIso (f : S ≃ₐ[R] T) : constantComplex (R:=R) S ≅ constantComplex (R:=R) T where
  hom := constantMap f.toAlgHom
  inv := constantMap f.symm.toAlgHom
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (f.symm_apply_apply x.val)
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (f.apply_symm_apply x.val)

def constantAlgebraIso (f : S ≃ₐ[R] T) : constantAlgebra (R:=R) S ≅ constantAlgebra (R:=R) T :=
  Mon_.mkIso (constantMapIso f) (constantMap_unit f.toAlgHom) (constantProductHom f.toAlgHom).mul_hom

end
end MaoLuKoszulDual
