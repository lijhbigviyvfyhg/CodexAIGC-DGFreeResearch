import MaoLuTensorShift.RelativeRegularNatural

namespace MaoLuTensorShift
open CategoryTheory DGAlgebra MaoLuDerivedTensor MaoLuBimod
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem underlyingTensorIso_naturality {A B C : DGAlgebra.Algebra R}
    {M M' : Bimod A B} {N N' : Bimod B C} (f : M⟶M') (g : N⟶N') :
    (tensorMap f g).hom≫(underlyingTensorIso M' N').hom=
      (underlyingTensorIso M N).hom≫relativeTensorMap ((forgetLeftAction A B).map f)
        ((forgetRightAction B C).map g) := by
  simpa only [underlyingTensorIso,Iso.refl_hom,Category.comp_id,Category.id_comp] using underlyingTensorMap f g

theorem intertwining_comp_two {C : Type*} [Category C] {X₀ X₁ X₂ : C}
    (a₀ : X₀⟶X₀) (a₁ : X₁⟶X₁) (a₂ : X₂⟶X₂)
    (f : X₀⟶X₁) (g : X₁⟶X₂) (h₁ : a₀≫f=f≫a₁) (h₂ : a₁≫g=g≫a₂) :
    a₀≫(f≫g)=(f≫g)≫a₂ := by
  rw [←Category.assoc,h₁,Category.assoc,h₂,Category.assoc]

end
end MaoLuTensorShift
