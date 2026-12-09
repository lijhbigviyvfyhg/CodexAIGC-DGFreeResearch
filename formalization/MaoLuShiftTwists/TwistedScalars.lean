import MaoLuShiftTwists.ConstantElements

namespace MaoLuShiftTwists
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuBimod MaoLuDerivedTensor MaoLuTwistFaithful MaoLuCentralBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem central_leftRestrict_left (σ : S ≃ₐ[R] S) (M : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    (leftElementAction _ _ (constantElement (R := R) s)).app
        (InternalBimodule.restrictLeftObj (constantAlgebraIso σ).inv (centralBimodule M)) =
      (scalarEnd M (σ.symm s)).hom :=
  (leftElement_restrictLeft (constantAlgebraIso σ).inv (centralBimodule M) (constantElement s)).trans
    ((congrArg (fun a => (leftElementAction _ _ a).app (centralBimodule M))
      (constantElement_map σ.symm.toAlgHom s)).trans (centralScalarEnd_leftElement M (σ.symm s)).symm)

theorem central_leftRestrict_right (σ : S ≃ₐ[R] S) (M : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    (rightElementAction _ _ (constantElement (R := R) s)).app
        (InternalBimodule.restrictLeftObj (constantAlgebraIso σ).inv (centralBimodule M)) =
      (scalarEnd M s).hom :=
  (rightElement_restrictLeft (constantAlgebraIso σ).inv (centralBimodule M) (constantElement s)).trans
    (centralScalarEnd_rightElement M s).symm

theorem central_rightRestrict_left (σ : S ≃ₐ[R] S) (M : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    (leftElementAction _ _ (constantElement (R := R) s)).app
        (InternalBimodule.restrictRightObj (constantAlgebraIso σ).hom (centralBimodule M)) =
      (scalarEnd M s).hom :=
  (leftElement_restrictRight (constantAlgebraIso σ).hom (centralBimodule M) (constantElement s)).trans
    (centralScalarEnd_leftElement M s).symm

theorem central_rightRestrict_right (σ : S ≃ₐ[R] S) (M : LeftModule (constantAlgebra (R := R) S)) (s : S) :
    (rightElementAction _ _ (constantElement (R := R) s)).app
        (InternalBimodule.restrictRightObj (constantAlgebraIso σ).hom (centralBimodule M)) =
      (scalarEnd M (σ s)).hom :=
  (rightElement_restrictRight (constantAlgebraIso σ).hom (centralBimodule M) (constantElement s)).trans
    ((congrArg (fun a => (rightElementAction _ _ a).app (centralBimodule M))
      (constantElement_map σ.toAlgHom s)).trans (centralScalarEnd_rightElement M (σ s)).symm)

theorem shifted_scalarEnd (n : ℤ) (s : S) :
    (scalarEnd (shiftedRegular (R := R) (S := S) n) s).hom =
      (shiftFunctor (Complex R) n).map (scalarEnd (regularModule (constantAlgebra (R := R) S)) s).hom :=
  (congrArg (fun f => f.hom) (scalarEnd_shift (regularModule (constantAlgebra (R := R) S)) s n)).trans
    (moduleShiftFunctor_map_hom _ n)

end
end MaoLuShiftTwists
