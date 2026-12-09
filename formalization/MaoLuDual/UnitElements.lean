import MaoLuDual.RegularVectorMaps

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def unitElem (E : DGAlgebra.Algebra R) : E.X.X 0 := algebraUnitComponent E 1

theorem unitElem_closed (E : DGAlgebra.Algebra R) : E.X.d 0 1 (unitElem E)=0 := by
  let η : 𝟙_ (DGAlgebra.Complex.{u,u} R) ⟶ E.X := @Mon_Class.one _ _ _ E.X E.mon
  have hz : (𝟙_ (DGAlgebra.Complex.{u,u} R)).d 0 1=0 := single_obj_d _ _ _ _ _
  have he := congrArg (fun f : (𝟙_ (DGAlgebra.Complex.{u,u} R)).X 0 ⟶ E.X.X 1 =>
    f ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv 1)) (η.comm 0 1)
  rw [hz,Limits.zero_comp] at he
  exact he

theorem unitElem_action (E : DGAlgebra.Algebra R) (N : LeftModule E) (j : ℤ) (v : N.X.X j) :
    actionComponent N 0 j j (by omega) (unitElem E ⊗ₜ[R] v)=v := by
  have he := congrArg (fun f : N.X.X j ⟶ N.X.X j => f v) (actionComponent_unit E N j)
  simpa only [ModuleCat.comp_apply,ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply] using he

theorem mulElem_unit_left (E : DGAlgebra.Algebra R) (j : ℤ) (v : E.X.X j) :
    mulElem E 0 j j (by omega) (unitElem E) v=v := unitElem_action E (regularModule E) j v

theorem unitElem_opposite (E : DGAlgebra.Algebra R) : unitElem (opposite E)=unitElem E := by
  have he := congrArg (fun f : 𝟙_ (DGAlgebra.Complex.{u,u} R) ⟶ E.X =>
    ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv ≫ f.f 0) 1) (opposite_one E)
  exact he

theorem mulElem_unit_right (E : DGAlgebra.Algebra R) (j : ℤ) (v : E.X.X j) :
    mulElem E j 0 j (by omega) v (unitElem E)=v := by
  have he := mulElem_unit_left (opposite E) j v
  rw [opposite_mulElem,unitElem_opposite] at he
  simpa only [zero_mul,Int.negOnePow_zero,one_smul] using he

def regularVectorBasis (E : DGAlgebra.Algebra R) (n : ℕ) (t : Fin n) : Fin n → E.X.X 0 :=
  Pi.single t (unitElem E)

theorem regularVector_expand (E : DGAlgebra.Algebra R) (n : ℕ) (p : ℤ) (v : Fin n → E.X.X p) :
    v=∑ t : Fin n, (fun s : Fin n =>
      mulElem E p 0 p (by omega) (v t) (regularVectorBasis E n t s)) := by
  funext s
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single s]
  · rw [regularVectorBasis,Pi.single_eq_same,mulElem_unit_right]
  · intro t _ hts
    rw [regularVectorBasis,Pi.single_eq_of_ne (Ne.symm hts),mulElem_zero_right]
  · exact fun h => (h (Finset.mem_univ s)).elim

end
end MaoLuDual
