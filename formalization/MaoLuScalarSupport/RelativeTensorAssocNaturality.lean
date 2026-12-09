import MaoLuScalarSupport.RelativeTensorHomComplex

universe u
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

@[reassoc]
theorem relativeTensorRightTensorHom_naturality_modules
    {M M' : RightModule A} {N N' : LeftModule A} (f : M ⟶ M') (g : N ⟶ N')
    (T : Complex.{u,u} R) :
    relativeTensorMap f g ▷ T ≫ relativeTensorRightTensorHom M' N' T =
      relativeTensorRightTensorHom M N T ≫
        relativeTensorMap f (InternalModule.rightTensorMap g (𝟙 T)) := by
  apply Cofork.IsColimit.hom_ext (relativeTensorRightTensorCoforkIsColimit M N T)
  change (relativeTensorπ M N ▷ T) ≫
    (relativeTensorMap f g ▷ T ≫ relativeTensorRightTensorHom M' N' T) =
      (relativeTensorπ M N ▷ T) ≫ (relativeTensorRightTensorHom M N T ≫
        relativeTensorMap f (InternalModule.rightTensorMap g (𝟙 T)))
  rw [← comp_whiskerRight_assoc, relativeTensorπ_map, comp_whiskerRight_assoc,
    relativeTensorRightTensorHom_π, relativeTensorRightTensorHom_π_assoc, relativeTensorπ_map]
  change (f.hom ⊗ₘ g.hom) ▷ T ≫ (α_ M'.X N'.X T).hom ≫ _ =
    (α_ M.X N.X T).hom ≫ (f.hom ⊗ₘ (g.hom ⊗ₘ 𝟙 T)) ≫ _
  simpa only [tensorHom_id] using
    (associator_naturality_assoc f.hom g.hom (𝟙 T) (relativeTensorπ M' (InternalModule.rightTensor N' T)))

end DGAlgebra
