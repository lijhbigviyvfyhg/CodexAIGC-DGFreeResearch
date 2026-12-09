import MaoLuKoszulExact.ShiftCancelComponents

namespace MaoLuKoszulExact
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem moduleShiftCancel_hom_hom (N : LeftModule A) (a b : ℤ) (h : a+b=0) :
    ((shiftFunctorCompIsoId (LeftModule A) a b h).hom.app N).hom =
      (shiftFunctorCompIsoId (Complex.{u,u} R) a b h).hom.app N.X := by
  change (forgetModule A).map ((shiftFunctorCompIsoId (LeftModule A) a b h).hom.app N) = _
  rw [Functor.map_shiftFunctorCompIsoId_hom_app]
  simp only [forgetModule_commShiftIso_hom_app]
  change 𝟙 _ ≫ (shiftFunctor (Complex.{u,u} R) b).map (𝟙 _) ≫ _ = _
  rw [(shiftFunctor (Complex.{u,u} R) b).map_id,Category.id_comp,Category.id_comp]
  rfl

theorem moduleShiftCancel_hom_f (N : LeftModule A) (a b : ℤ) (h : a+b=0) (q : ℤ) :
    (((shiftFunctorCompIsoId (LeftModule A) a b h).hom.app N).hom).f q =
      (N.X.XIsoOfEq (show (q+b)+a=q by omega)).hom := by
  rw [moduleShiftCancel_hom_hom,complexShiftCancel_hom_f]

end
end MaoLuKoszulExact


