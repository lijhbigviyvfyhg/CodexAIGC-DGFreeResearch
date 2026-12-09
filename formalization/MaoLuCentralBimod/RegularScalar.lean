import MaoLuCentralBimod.TensorScalars

namespace MaoLuCentralBimod
open CategoryTheory MonoidalCategory HomologicalComplex Limits DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuBimod MaoLuDerivedTensor MaoLuTwistFaithful
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem scalarEnd_leftElement (M : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    (scalarEnd M s).hom =
      (leftElementAction _ _ (constantElement (R := R) s)).app
        (InternalModule.toBimodObj (constantAlgebra (R := R) S) M) := by
  have h := centralScalarEnd_leftElement M s
  change (scalarEnd M s).hom = (λ_ M.X).inv ≫ constantElement s ▷ M.X ≫
    (centralBimodule M).actLeft at h
  rw [central_left_action] at h
  exact h

theorem relativeTensorScalar_regular (M : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    (relativeTensorCovariant (forgetLeftActionObj (centralBimodule M))).map
        (scalarEnd (regularModule (constantAlgebra (R := R) S)) s) ≫
        (relativeTensorRegularIso (forgetLeftActionObj (centralBimodule M))).hom =
      (relativeTensorRegularIso (forgetLeftActionObj (centralBimodule M))).hom ≫ (scalarEnd M s).hom := by
  let A := constantAlgebra (R := R) S
  let P := forgetLeftActionObj (centralBimodule M)
  let N := regularModule A
  let f : P ⟶ P := (forgetLeftAction A A).map (centralScalarEnd M s)
  have hf : f.hom = (rightElementAction _ _ (constantElement (R := R) s)).app P :=
    centralScalarEnd_rightElement M s
  have hb : relativeTensorMap (𝟙 P) (scalarEnd N s) = relativeTensorMap f (𝟙 N) := by
    apply relativeTensor_hom_ext P N
    rw [relativeTensorπ_map,relativeTensorπ_map]
    change (𝟙 P.X ⊗ₘ (scalarEnd N s).hom) ≫ relativeTensorπ P N =
      (f.hom ⊗ₘ 𝟙 N.X) ≫ relativeTensorπ P N
    rw [MonoidalCategory.id_tensorHom,MonoidalCategory.tensorHom_id,hf,scalarEnd_leftElement]
    exact (balanced_element P (InternalModule.toBimodObj A N) (constantElement s)).symm
  change relativeTensorMap (𝟙 P) (scalarEnd N s) ≫ (relativeTensorRegularIso P).hom =
    (relativeTensorRegularIso P).hom ≫ f.hom
  rw [hb]
  apply relativeTensor_hom_ext P N
  rw [relativeTensorπ_map_assoc]
  change (f.hom ⊗ₘ 𝟙 N.X) ≫ relativeTensorπ P N ≫ (relativeTensorRegularIso P).hom =
    relativeTensorπ P N ≫ (relativeTensorRegularIso P).hom ≫ f.hom
  have hu : relativeTensorπ P N ≫ (relativeTensorRegularIso P).hom = P.actRight :=
    coequalizer.π_desc _ _
  rw [hu,←Category.assoc,hu,MonoidalCategory.tensorHom_id]
  exact f.right_act_hom.symm

end
end MaoLuCentralBimod
