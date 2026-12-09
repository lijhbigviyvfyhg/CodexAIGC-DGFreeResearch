import DGAlgebra.ModuleShiftForget

namespace MaoLuKoszulExact
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem complexShiftCancel_hom_f (K : Complex.{u,u} R) (a b : ℤ) (h : a+b=0) (q : ℤ) :
    ((shiftFunctorCompIsoId (Complex.{u,u} R) a b h).hom.app K).f q =
      (K.XIsoOfEq (show (q+b)+a=q by omega)).hom := by
  simp only [shiftFunctorCompIsoId,Iso.trans_hom,NatTrans.comp_app,
    Iso.symm_hom,HomologicalComplex.comp_f,CochainComplex.shiftFunctorAdd'_inv_app_f',
    CochainComplex.shiftFunctorZero_hom_app_f]
  simp [HomologicalComplex.XIsoOfEq]

end
end MaoLuKoszulExact
