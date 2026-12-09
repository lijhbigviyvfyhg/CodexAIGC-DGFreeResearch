import DGAlgebra.ModuleHomShiftNaturality
import Mathlib.CategoryTheory.Shift.CommShift

/-! Coherent commutation of the covariant Hom complex with integer shifts. -/

universe u
set_option maxHeartbeats 1500000
open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleHomRightShiftIso_hom_f (M N : LeftModule A) (n q : ℤ)
    (z : (moduleHomComplex M N)⟦n⟧.X q) :
    ((moduleHomRightShiftIso M N n).hom.f q z).val = z.val.rightShift n q rfl := rfl

theorem moduleHomPostcomp_f_val (M : LeftModule A) {N P : LeftModule A}
    (f : N ⟶ P) (q : ℤ) (z : aLinearCochains M N q) :
    ((moduleHomPostcomp M f).f q z).val = z.val.comp (Cochain.ofHom f.hom) (add_zero q) := rfl

theorem moduleHomComplex_cast_v (M N : LeftModule A) {n m : ℤ} (h : n = m)
    (z : aLinearCochains M N n) (p q : ℤ) (hpn : p + n = q) (hpm : p + m = q) :
    (((moduleHomComplex M N).XIsoOfEq h).hom z).val.v p q hpm = z.val.v p q hpn := by
  subst m
  rfl

def moduleHomCovariantRightShiftIso (M : LeftModule A) (n : ℤ) :
    moduleHomCovariant M ⋙ shiftFunctor (Complex.{u, u} R) n ≅
      shiftFunctor (LeftModule A) n ⋙ moduleHomCovariant M :=
  NatIso.ofComponents (fun N => moduleHomRightShiftIso M N n) (by
    intro N P f
    change (moduleHomPostcomp M f)⟦n⟧' ≫ (moduleHomRightShiftIso M P n).hom =
      (moduleHomRightShiftIso M N n).hom ≫ moduleHomPostcomp M (f⟦n⟧')
    simpa only [moduleShiftStrictMap_eq] using moduleHomRightShiftIso_postcomp M f n)

instance moduleHomCovariant_commShift (M : LeftModule A) :
    (moduleHomCovariant M).CommShift ℤ where
  iso n := (moduleHomCovariantRightShiftIso M n).symm
  zero := by
    apply Iso.symm_bijective.injective
    apply Iso.ext
    apply NatTrans.ext
    funext N
    change (moduleHomRightShiftIso M N 0).hom =
      (shiftFunctorZero (Complex.{u, u} R) ℤ).hom.app (moduleHomComplex M N) ≫
        moduleHomPostcomp M (moduleShiftZeroIso N).inv
    ext q z
    apply Subtype.ext
    apply Cochain.ext
    intro p t hpt
    change (z.val.rightShift 0 q rfl).v p t hpt =
      ((((shiftFunctorZero (Complex.{u, u} R) ℤ).hom.app (moduleHomComplex M N)).f q z).val.comp
        (Cochain.ofHom (moduleShiftZeroIso N).inv.hom) (add_zero q)).v p t hpt
    rw [cochain_rightShift_v', Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
      moduleShiftZeroIso_inv_hom, CochainComplex.shiftFunctorZero_inv_app_f,
      Cochain.v_comp_XIsoOfEq_hom, CochainComplex.shiftFunctorZero_hom_app_f]
    exact (moduleHomComplex_cast_v M N (add_zero q) z p (t + 0) (by omega) (by omega)).symm
  add a b := by
    apply Iso.symm_bijective.injective
    apply Iso.ext
    apply NatTrans.ext
    funext N
    change (moduleHomRightShiftIso M N (a + b)).hom =
      (shiftFunctorAdd (Complex.{u, u} R) a b).hom.app (moduleHomComplex M N) ≫
        ((moduleHomRightShiftIso M N a).hom)⟦b⟧' ≫
          (moduleHomRightShiftIso M (shiftModule N a) b).hom ≫
            moduleHomPostcomp M (moduleShiftAddIso N a b).inv
    ext q z
    apply Subtype.ext
    apply Cochain.ext
    intro p t hpt
    let z' : aLinearCochains M N ((q + b) + a) :=
      ((shiftFunctorAdd (Complex.{u, u} R) a b).hom.app (moduleHomComplex M N)).f q z
    change (z.val.rightShift (a + b) q rfl).v p t hpt =
      (((z'.val.rightShift a (q + b) rfl).rightShift b q rfl).comp
        (Cochain.ofHom (moduleShiftAddIso N a b).inv.hom) (add_zero q)).v p t hpt
    dsimp only [z']
    rw [cochain_rightShift_v', Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
      moduleShiftAddIso_inv_hom, CochainComplex.shiftFunctorAdd_inv_app_f,
      cochain_rightShift_v', cochain_rightShift_v', Cochain.v_comp_XIsoOfEq_hom,
      CochainComplex.shiftFunctorAdd_hom_app_f]
    exact (moduleHomComplex_cast_v M N (show q + (a + b) = (q + b) + a by omega)
      z p (t + (a + b)) (by omega) (by omega)).symm

end DGAlgebra
