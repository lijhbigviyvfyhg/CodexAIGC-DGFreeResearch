import MaoLuExactModels.OrdinaryShift

namespace MaoLuExactModels
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem ordinaryXIsoOfEq_apply (M : LeftModule (constantAlgebra (R := R) S))
    {p q : ℤ} (h : p=q) (m : M.X.X p) :
    ((ordinaryComplex M).XIsoOfEq h).hom m=(M.X.XIsoOfEq h).hom m := by
  subst q
  rfl

theorem componentCast_roundTrip (K : Complex R) {p q : ℤ} (h : p=q) (h' : q=p)
    (m : K.X p) : m=(K.XIsoOfEq h').hom ((K.XIsoOfEq h).hom m) := by
  subst q
  rfl

theorem ordinaryShiftNatIso_zero : ordinaryShiftNatIso (R := R) (S := S) 0=
    Functor.CommShift.isoZero toOrdinary ℤ := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  rw [Functor.CommShift.isoZero_hom_app]
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply]
  change m=((shiftFunctorZero (CochainComplex (ModuleCat S) ℤ) ℤ).inv.app (ordinaryComplex M)).f q
    (((moduleShiftZeroIso M).hom.hom).f q m)
  rw [CochainComplex.shiftFunctorZero_inv_app_f,moduleShiftZeroIso_hom_hom,
    CochainComplex.shiftFunctorZero_hom_app_f]
  erw [ordinaryXIsoOfEq_apply]
  exact componentCast_roundTrip M.X _ _ m

theorem ordinaryShiftNatIso_add (a b : ℤ) : ordinaryShiftNatIso (R := R) (S := S) (a+b)=
    Functor.CommShift.isoAdd (ordinaryShiftNatIso a) (ordinaryShiftNatIso b) := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  rw [Functor.CommShift.isoAdd_hom_app]
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply]
  change m=((shiftFunctorAdd (CochainComplex (ModuleCat S) ℤ) a b).inv.app (ordinaryComplex M)).f q
    (((moduleShiftAddIso M a b).hom.hom).f q m)
  rw [CochainComplex.shiftFunctorAdd_inv_app_f,moduleShiftAddIso_hom_hom,
    CochainComplex.shiftFunctorAdd_hom_app_f]
  erw [ordinaryXIsoOfEq_apply]
  exact componentCast_roundTrip M.X _ _ m

instance toOrdinary_commShift : (toOrdinary (R := R) (S := S)).CommShift ℤ where
  iso := ordinaryShiftNatIso
  zero := ordinaryShiftNatIso_zero
  add := ordinaryShiftNatIso_add

end
end MaoLuExactModels
