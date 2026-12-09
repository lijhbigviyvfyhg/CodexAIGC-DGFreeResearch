import MaoLuTensorShift.LeftScalarEnd

namespace MaoLuTensorShift
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual
open MaoLuConstantModules MaoLuCentralBimod MaoLuBimod MaoLuDerivedTensor MaoLuTwistFaithful
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem leftScalarEnd_element (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S) :
    (leftScalarEnd P s).hom=(leftElementAction _ _ (constantElement (R := R) s)).app P :=
  scalarEnd_leftElement ((forgetRightAction _ _).obj P) s

theorem tensor_leftScalarEnd (P N : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S) :
    (leftScalarEnd (P.tensorBimod N) s).hom=(tensorMap (leftScalarEnd P s) (𝟙 N)).hom := by
  apply coequalizer.hom_ext
  rw [leftScalarEnd_element,underlyingTensorMap]
  change relativeTensorπ (forgetLeftActionObj P) ((forgetRightAction _ _).obj N)≫
      (leftElementAction _ _ (constantElement s)).app (P.tensorBimod N)=
    relativeTensorπ (forgetLeftActionObj P) ((forgetRightAction _ _).obj N)≫
      relativeTensorMap (leftScalarRightEnd P s) ((forgetRightAction _ _).map (𝟙 N))
  rw [relativeTensorπ_map]
  simp only [CategoryTheory.Functor.map_id,Mod_.id_hom']
  change relativeTensorπ (forgetLeftActionObj P) ((forgetRightAction _ _).obj N)≫
      (leftElementAction _ _ (constantElement s)).app (P.tensorBimod N)=
    ((leftScalarEnd P s).hom ⊗ₘ 𝟙 N.X)≫
      relativeTensorπ (forgetLeftActionObj P) ((forgetRightAction _ _).obj N)
  rw [leftScalarEnd_element P s,MonoidalCategory.tensorHom_id]
  exact tensor_left_element P N (constantElement s)

end
end MaoLuTensorShift
