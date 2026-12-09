import MaoLuTensorShift.RelativeShiftNatural

namespace MaoLuTensorShift
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra CategoryTheory.Limits
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem relativeTensorMap_square {M M' : RightModule A} {N N' : LeftModule A}
    (f : M⟶M') (g : N⟶N') :
    relativeTensorMap f (𝟙 N)≫relativeTensorMap (𝟙 M') g=
      relativeTensorMap (𝟙 M) g≫relativeTensorMap f (𝟙 N') := by
  rw [←relativeTensorMap_comp,←relativeTensorMap_comp]
  simp only [Category.comp_id,Category.id_comp]

theorem relativeTensorRegularIso_naturality {M M' : RightModule A} (f : M⟶M') :
    relativeTensorMap f (𝟙 (regularModule A))≫(relativeTensorRegularIso M').hom=
      (relativeTensorRegularIso M).hom≫f.hom := by
  apply relativeTensor_hom_ext M (regularModule A)
  rw [relativeTensorπ_map_assoc]
  change (f.hom ⊗ₘ 𝟙 (regularModule A).X)≫relativeTensorπ M' (regularModule A)≫(relativeTensorRegularIso M').hom=
    relativeTensorπ M (regularModule A)≫(relativeTensorRegularIso M).hom≫f.hom
  have hM : relativeTensorπ M (regularModule A)≫(relativeTensorRegularIso M).hom=M.actRight :=
    coequalizer.π_desc _ _
  have hM' : relativeTensorπ M' (regularModule A)≫(relativeTensorRegularIso M').hom=M'.actRight :=
    coequalizer.π_desc _ _
  rw [hM',←Category.assoc,hM,MonoidalCategory.tensorHom_id]
  exact f.right_act_hom.symm

end
end MaoLuTensorShift
