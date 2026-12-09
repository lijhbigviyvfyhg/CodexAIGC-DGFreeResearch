import MaoLuCentralBimod.BimoduleScalars

namespace MaoLuCentralBimod
open CategoryTheory MonoidalCategory HomologicalComplex Limits DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuBimod MaoLuDerivedTensor MaoLuTwistFaithful
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem central_element_equal (M : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    (leftElementAction _ _ (constantElement (R := R) s)).app (centralBimodule M) =
      (rightElementAction _ _ (constantElement (R := R) s)).app (centralBimodule M) :=
  (centralScalarEnd_leftElement M s).symm.trans (centralScalarEnd_rightElement M s)

def centralTensorScalar (M N : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    (centralTensor (centralBimodule M) (centralBimodule N)).X ⟶
      (centralTensor (centralBimodule M) (centralBimodule N)).X :=
  balancedTensorWhiskerLeft (centralBimodule M) (centralScalarEnd N s)

theorem centralTensorScalar_left (M N : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    (leftElementAction _ _ (constantElement (R := R) s)).app
      (centralTensor (centralBimodule M) (centralBimodule N)) = centralTensorScalar M N s := by
  apply coequalizer.hom_ext
  exact (tensor_left_element (centralBimodule M) (centralBimodule N) (constantElement s)).trans
    ((congrArg (fun t => (t ▷ N.X) ≫ coequalizer.π _ _) (central_element_equal M s)).trans
      ((balanced_element (centralBimodule M) (centralBimodule N) (constantElement s)).trans
        ((congrArg (fun t => (centralBimodule M).X ◁ t ≫ coequalizer.π _ _)
          (centralScalarEnd_leftElement N s).symm).trans
            (balancedTensorWhiskerLeft_π (centralBimodule M) (centralScalarEnd N s)).symm)))

theorem centralTensorScalar_right (M N : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    (rightElementAction _ _ (constantElement (R := R) s)).app
      (centralTensor (centralBimodule M) (centralBimodule N)) = centralTensorScalar M N s := by
  apply coequalizer.hom_ext
  exact (tensor_right_element (centralBimodule M) (centralBimodule N) (constantElement s)).trans
    ((congrArg (fun t => (centralBimodule M).X ◁ t ≫ coequalizer.π _ _)
      (centralScalarEnd_rightElement N s).symm).trans
        (balancedTensorWhiskerLeft_π (centralBimodule M) (centralScalarEnd N s)).symm)

theorem centralTensorScalar_covariant (M N : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    centralTensorScalar M N s =
      (relativeTensorCovariant (forgetLeftActionObj (centralBimodule M))).map
        ((forgetRightAction _ _).map (centralScalarEnd N s)) := by
  apply coequalizer.hom_ext
  exact (balancedTensorWhiskerLeft_π (centralBimodule M) (centralScalarEnd N s)).trans
    ((congrArg (fun t => t ≫ relativeTensorπ (forgetLeftActionObj (centralBimodule M))
      ((forgetRightAction _ _).obj (centralBimodule N)))
        (MonoidalCategory.id_tensorHom M.X (scalarEnd N s).hom).symm).trans
      (relativeTensorπ_map (𝟙 (forgetLeftActionObj (centralBimodule M)))
        ((forgetRightAction _ _).map (centralScalarEnd N s))).symm)

theorem centralTensorScalar_contravariant (M N : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    centralTensorScalar M N s =
      relativeTensorMap ((forgetLeftAction _ _).map (centralScalarEnd M s))
        (𝟙 ((forgetRightAction _ _).obj (centralBimodule N))) := by
  apply coequalizer.hom_ext
  exact (balancedTensorWhiskerLeft_π (centralBimodule M) (centralScalarEnd N s)).trans
    ((congrArg (fun t => M.X ◁ t ≫ coequalizer.π _ _) (centralScalarEnd_leftElement N s)).trans
      ((balanced_element (centralBimodule M) (centralBimodule N) (constantElement s)).symm.trans
        ((congrArg (fun t => t ▷ N.X ≫ coequalizer.π _ _) (centralScalarEnd_rightElement M s).symm).trans
          ((congrArg (fun t => t ≫ relativeTensorπ (forgetLeftActionObj (centralBimodule M))
            ((forgetRightAction _ _).obj (centralBimodule N)))
              (MonoidalCategory.tensorHom_id (scalarEnd M s).hom N.X).symm).trans
            (relativeTensorπ_map ((forgetLeftAction _ _).map (centralScalarEnd M s))
              (𝟙 ((forgetRightAction _ _).obj (centralBimodule N)))).symm))))

end
end MaoLuCentralBimod
