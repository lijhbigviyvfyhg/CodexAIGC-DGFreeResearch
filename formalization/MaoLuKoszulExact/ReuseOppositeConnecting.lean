import MaoLuKoszulExact.ModuleShiftCancelComponents
import MaoLuKoszulExact.ReuseOppositeTriangle
import DGAlgebra.ModuleTriangulated

open DGAlgebra

universe u
set_option maxHeartbeats 1500000
open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open HomologicalComplex CochainComplex CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact
variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

theorem complexShiftCompIsoId_hom_f (K : Complex.{u, u} R) (a b : ℤ)
    (h : a + b = 0) (q : ℤ) :
    ((shiftFunctorCompIsoId (Complex.{u, u} R) a b h).hom.app K).f q =
      (K.XIsoOfEq (show (q + b) + a = q by omega)).hom := by
  simp only [shiftFunctorCompIsoId, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    HomologicalComplex.comp_f, CochainComplex.shiftFunctorAdd'_inv_app_f',
    CochainComplex.shiftFunctorZero_hom_app_f, HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]

theorem forgetModule_map_shiftCompIsoId (M : LeftModule A) (a b : ℤ) (h : a + b = 0) :
    ((shiftFunctorCompIsoId (LeftModule A) a b h).hom.app M).hom =
      (shiftFunctorCompIsoId (Complex.{u, u} R) a b h).hom.app M.X :=
  moduleShiftCancel_hom_hom M a b h

def moduleOppositeConnecting (f : M ⟶ N) : shiftModule (moduleCone f) (-1) ⟶ M :=
  (((triangleOpEquivalence (LeftModule A)).functor.obj
    (Opposite.op (moduleStandardTriangle f))).mor₃).unop

theorem moduleOppositeConnecting_hom (f : M ⟶ N) :
    (moduleOppositeConnecting f).hom =
      (coneProjectionUnderlying f)⟦(-1 : ℤ)⟧' ≫
        (shiftFunctorCompIsoId (Complex.{u, u} R) 1 (-1) (add_neg_cancel 1)).hom.app M.X := by
  unfold moduleOppositeConnecting
  rw [triangleOp_mor3_unop]
  change (forgetModule A).map ((moduleConeProj f)⟦(-1 : ℤ)⟧' ≫ _) = _
  rw [Functor.map_comp, forgetModule_map_shift]
  exact congrArg (fun g => (coneProjectionUnderlying f)⟦(-1 : ℤ)⟧' ≫ g)
    (forgetModule_map_shiftCompIsoId M 1 (-1) (add_neg_cancel 1))

theorem moduleOppositeConnecting_hom_f (f : M ⟶ N) (q : ℤ) :
    (moduleOppositeConnecting f).hom.f q =
      (mappingCone.fst f.hom).val.v (q + (-1)) q (by omega) := by
  rw [moduleOppositeConnecting_hom, HomologicalComplex.comp_f,
    CochainComplex.shiftFunctor_map_f', complexShiftCompIsoId_hom_f]
  change (mappingCone.fst f.hom).val.v (q + (-1)) ((q + (-1)) + 1) rfl ≫
    (M.X.XIsoOfEq (show (q + (-1)) + 1 = q by omega)).hom = _
  rw [Cochain.v_comp_XIsoOfEq_hom]

end MaoLuKoszulExact
