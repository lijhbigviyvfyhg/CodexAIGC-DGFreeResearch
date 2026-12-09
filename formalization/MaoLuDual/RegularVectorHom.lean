import MaoLuDual.UnitElements
import MaoLuDual.TwistMaps

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem homogeneousAction_assoc (E : DGAlgebra.Algebra R) (N : LeftModule E)
    (i j k p s q : ℤ) (hp : i+j=p) (hs : j+k=s) (h : i+j+k=q)
    (a : E.X.X i) (b : E.X.X j) (v : N.X.X k) :
    homogeneousAction N p k q (by omega) (mulElem E i j p hp a b) v=
      homogeneousAction N i s q (by omega) a (homogeneousAction N j k s hs b v) :=
  leftElem_assoc' (InternalModule.toBimodObj E N) i j k p s q hp hs h a b v

theorem homogeneousAction_units_right (E : DGAlgebra.Algebra R) (N : LeftModule E)
    (i j q : ℤ) (h : i+j=q) (a : E.X.X i) (s : ℤˣ) (v : N.X.X j) :
    homogeneousAction N i j q h a (s • v)=s • homogeneousAction N i j q h a v :=
  leftElem_units_right (InternalModule.toBimodObj E N) i j q h s a v

def vectorFromBasisCochain (E : DGAlgebra.Algebra R) (n : ℕ) (N : LeftModule E)
    (r : ℤ) (u : Fin n → N.X.X r) : Cochain (regularVectorModule E n).X N.X r :=
  Cochain.mk fun p q h => ModuleCat.ofHom {
    toFun v := (r*p).negOnePow • ∑ t : Fin n, homogeneousAction N p r q h (v t) (u t)
    map_add' v w := by
      simp only [Pi.add_apply,map_add,LinearMap.add_apply,Finset.sum_add_distrib,smul_add]
    map_smul' s v := by
      simp only [Pi.smul_apply,map_smul,LinearMap.smul_apply,← Finset.smul_sum]
      exact smul_comm (r*p).negOnePow s _ }

@[simp] theorem vectorFromBasis_v (E : DGAlgebra.Algebra R) (n : ℕ) (N : LeftModule E)
    (r p q : ℤ) (h : p+r=q) (u : Fin n → N.X.X r) (v : Fin n → E.X.X p) :
    (vectorFromBasisCochain E n N r u).v p q h v=
      (r*p).negOnePow • ∑ t : Fin n, homogeneousAction N p r q h (v t) (u t) := rfl

theorem vectorFromBasis_aLinear (E : DGAlgebra.Algebra R) (n : ℕ) (N : LeftModule E)
    (r : ℤ) (u : Fin n → N.X.X r) :
    IsALinear (M:=regularVectorModule E n) (N:=N) (vectorFromBasisCochain E n N r u) := by
  apply (isALinear_iff_components _).2
  intro i j q h
  rw [regularVectorModule_actionComponent]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a v
  change (r*(i+j)).negOnePow •
      ∑ t : Fin n, homogeneousAction N (i+j) r q (by omega) (mulElem E i j (i+j) rfl a (v t)) (u t)=
    (r*i).negOnePow • homogeneousAction N i (j+r) q (by omega) a
      ((r*j).negOnePow • ∑ t : Fin n, homogeneousAction N j r (j+r) rfl (v t) (u t))
  rw [homogeneousAction_units_right,map_sum,smul_smul,Int.mul_add,Int.negOnePow_add]
  apply congrArg (fun x => ((r*i).negOnePow*(r*j).negOnePow) • x)
  apply Finset.sum_congr rfl
  intro t _
  exact homogeneousAction_assoc E N i j r (i+j) (j+r) q rfl rfl h a (v t) (u t)

def vectorFromBasis (E : DGAlgebra.Algebra R) (n : ℕ) (N : LeftModule E)
    (r : ℤ) (u : Fin n → N.X.X r) : aLinearCochains (regularVectorModule E n) N r :=
  ⟨vectorFromBasisCochain E n N r u,vectorFromBasis_aLinear E n N r u⟩

def vectorEvaluateBasis (E : DGAlgebra.Algebra R) (n : ℕ) (N : LeftModule E) (r : ℤ) :
    aLinearCochains (regularVectorModule E n) N r →ₗ[R] (Fin n → N.X.X r) where
  toFun f t := f.val.v 0 r (zero_add r) (regularVectorBasis E n t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem vectorEvaluate_fromBasis (E : DGAlgebra.Algebra R) (n : ℕ) (N : LeftModule E)
    (r : ℤ) (u : Fin n → N.X.X r) :
    vectorEvaluateBasis E n N r (vectorFromBasis E n N r u)=u := by
  funext t
  change (vectorFromBasisCochain E n N r u).v 0 r (zero_add r) (regularVectorBasis E n t)=u t
  rw [vectorFromBasis_v]
  simp only [mul_zero,Int.negOnePow_zero,one_smul]
  rw [Finset.sum_eq_single t]
  · rw [regularVectorBasis,Pi.single_eq_same]
    change actionComponent N 0 r r (zero_add r) ((unitElem E) ⊗ₜ[R] u t)=u t
    exact unitElem_action E N r (u t)
  · intro s _ hst
    rw [regularVectorBasis,Pi.single_eq_of_ne hst,map_zero,LinearMap.zero_apply]
  · exact fun h => (h (Finset.mem_univ t)).elim

theorem vectorFrom_evaluateBasis (E : DGAlgebra.Algebra R) (n : ℕ) (N : LeftModule E)
    (r : ℤ) (f : aLinearCochains (regularVectorModule E n) N r) :
    vectorFromBasis E n N r (vectorEvaluateBasis E n N r f)=f := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have hv : v=∑ t : Fin n, regularVectorAction E n p 0 p (add_zero p)
      ((v t) ⊗ₜ[R] regularVectorBasis E n t) := regularVector_expand E n p v
  change (vectorFromBasisCochain E n N r (vectorEvaluateBasis E n N r f)).v p q h v=f.val.v p q h v
  rw [vectorFromBasis_v]
  conv_rhs => rw [hv,map_sum]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hc := Cochain.congr_v (f.property p (p+r) rfl (v t)) 0 q (by omega)
  rw [Cochain.comp_v _ _ rfl 0 p q (by omega) h,Cochain.units_smul_v,
    Cochain.comp_v _ _ (by omega) 0 r q (by omega) (by omega)] at hc
  have he := congrArg (fun g => g (regularVectorBasis E n t)) hc
  simp only [actionCochain,Cochain.mk_v,add_zero,zero_add] at he
  change f.val.v p q h
      (homogeneousAction (regularVectorModule E n) p 0 p (add_zero p) (v t) (regularVectorBasis E n t))=
    (r*p).negOnePow • homogeneousAction N p r q h (v t)
      (f.val.v 0 r (zero_add r) (regularVectorBasis E n t)) at he
  have ha : homogeneousAction (regularVectorModule E n) p 0 p (add_zero p) (v t) (regularVectorBasis E n t)=
      regularVectorAction E n p 0 p (add_zero p) ((v t) ⊗ₜ[R] regularVectorBasis E n t) := by
    unfold homogeneousAction
    rw [regularVectorModule_actionComponent]
    rfl
  rw [ha] at he
  exact he.symm

/-- Actual signed homogeneous maps out of a finite free graded DG module are determined by the basis. -/
def vectorHomBasisEquiv (E : DGAlgebra.Algebra R) (n : ℕ) (N : LeftModule E) (r : ℤ) :
    aLinearCochains (regularVectorModule E n) N r ≃ₗ[R] (Fin n → N.X.X r) :=
  LinearEquiv.ofBijective (vectorEvaluateBasis E n N r) ⟨
    fun f g h => (vectorFrom_evaluateBasis E n N r f).symm.trans
      ((congrArg (vectorFromBasis E n N r) h).trans (vectorFrom_evaluateBasis E n N r g)),
    fun u => ⟨vectorFromBasis E n N r u,vectorEvaluate_fromBasis E n N r u⟩⟩

end
end MaoLuDual
