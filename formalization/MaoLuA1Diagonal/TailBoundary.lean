import MaoLuA1Diagonal.UniversalHomotopy

namespace MaoLuA1Diagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuFreeDiagonal
open CochainComplex.HomComplex
noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 300000

def genericTailLinear (E : DGAlgebra.Algebra R) (q : ℤ) : E.X.X q →ₗ[R] (Fin 4 → E.X.X q) where
  toFun x := ![0,0,0,x]
  map_add' a b := by
    funext t
    fin_cases t
    all_goals first | rfl | exact (add_zero _).symm
  map_smul' r a := by
    funext t
    fin_cases t
    all_goals first | rfl | exact (smul_zero r).symm

theorem universalModule_d_typed (E : DGAlgebra.Algebra R) (c : OperatorMaurerPair E)
    (b : aLinearCochains (regularModule E) (regularModule E) 1)
    (hb : δ 1 2 b.val+b.val.comp (n₁₂:=2) b.val (by omega)=0)
    (p q : ℤ) (h : p+1=q) (v : Fin 4 → E.X.X p) :
    (universalModule E c b hb).X.d p q v=
      ![E.X.d p q (v 0)+cochainLinear E c.z p q h (v 1)+cochainLinear E c.a p q h (v 2)+cochainLinear E b p q h (v 3),
        E.X.d p q (v 1)+cochainLinear E c.z p q h (v 2),E.X.d p q (v 2),
        E.X.d p q (v 3)+cochainLinear E b p q h (v 3)] := universalModule_d E c b hb p q h v

theorem universalModule_d_tail (E : DGAlgebra.Algebra R) (c : OperatorMaurerPair E)
    (b : aLinearCochains (regularModule E) (regularModule E) 1)
    (hb : δ 1 2 b.val+b.val.comp (n₁₂:=2) b.val (by omega)=0)
    (p q : ℤ) (h : p+1=q) (x : E.X.X p) :
    (universalModule E c b hb).X.d p q (genericTailLinear E p x)=
      ![cochainLinear E b p q h x,0,0,E.X.d p q x+cochainLinear E b p q h x] := by
  rw [universalModule_d_typed E c b hb p q h]
  funext t
  fin_cases t
  · change E.X.d p q 0+cochainLinear E c.z p q h 0+cochainLinear E c.a p q h 0+
      cochainLinear E b p q h x=cochainLinear E b p q h x
    rw [map_zero,map_zero,map_zero,zero_add,zero_add,zero_add]
  · change E.X.d p q 0+cochainLinear E c.z p q h 0=0
    rw [map_zero,map_zero,add_zero]
  · exact map_zero _
  · rfl

theorem a1BOperator_linear (p q : ℤ) (h : p+1=q) :
    cochainLinear (E1 R) (a1BOperator R) p q h=oddLinear (E1 R) (bDifference R) p q h := rfl

variable (R : Type) [CommRing R]

def lastCoefficient (q : ℤ) : (U1 R).X.X q →ₗ[R] (E1 R).X.X q where
  toFun v := v 3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tailLinear (q : ℤ) : (E1 R).X.X q →ₗ[R] (U1 R).X.X q := genericTailLinear (E1 R) q

theorem u1_d_last (p q : ℤ) (h : p+1=q) (v : (U1 R).X.X p) :
    (U1 R).X.d p q v 3=qDifferential p q (v 3) := by
  have he := congrFun (universalModule_d (E1 R) (a1PairOperators R) (a1BOperator R)
    (singleTwist_MC (E1 R) (bDifference R) (bDifference_square R)) p q h v) 3
  exact he.trans (singleTwist_d (E1 R) (bDifference R) (bDifference_square R) p q h (v 3)).symm

theorem u1_d_tail (p q : ℤ) (h : p+1=q) (x : (E1 R).X.X p) :
    (U1 R).X.d p q (tailLinear R p x)=
      ![oddLinear (E1 R) (bDifference R) p q h x,0,0,qDifferential p q x] := by
  have he := universalModule_d_tail (E1 R) (a1PairOperators R) (a1BOperator R)
    (singleTwist_MC (E1 R) (bDifference R) (bDifference_square R)) p q h x
  rw [a1BOperator_linear] at he
  have hq : qDifferential p q x=(E1 R).X.d p q x+oddLinear (E1 R) (bDifference R) p q h x :=
    singleTwist_d (E1 R) (bDifference R) (bDifference_square R) p q h x
  rw [hq]
  exact he

def tailHomotopyLinear (q p : ℤ) (h : q-1=p) : (U1 R).X.X q →ₗ[R] (U1 R).X.X p :=
  (tailLinear R p).comp ((nativeTwistHomotopy q p h).comp (lastCoefficient R q))

def tailHomotopyCochain : Cochain (U1 R).X (U1 R).X (-1) :=
  Cochain.mk fun q p h => ModuleCat.ofHom (tailHomotopyLinear R q p (by omega))

def tailBoundary : (U1 R).X ⟶ (U1 R).X :=
  Cocycle.homOf (Cocycle.mk (δ (-1) 0 (tailHomotopyCochain R)) 1 (by omega)
    (δ_δ (-1) 0 1 (tailHomotopyCochain R)))

theorem tailBoundary_ofHom : Cochain.ofHom (tailBoundary R)=δ (-1) 0 (tailHomotopyCochain R) :=
  Cocycle.cochain_ofHom_homOf_eq_coe _

theorem tailBoundary_f (q : ℤ) (v : (U1 R).X.X q) :
    (tailBoundary R).f q v=
      ![oddLinear (E1 R) (bDifference R) (q-1) q (by omega)
        (nativeTwistHomotopy q (q-1) rfl (v 3)),0,0,v 3] := by
  change (δ (-1) 0 (tailHomotopyCochain R)).v q q (add_zero q) v=_
  rw [δ_v (-1) 0 (by omega) _ q q (add_zero q) (q-1) (q+1) (by omega) rfl]
  simp only [Int.negOnePow_zero,one_smul]
  change (U1 R).X.d (q-1) q (tailLinear R (q-1) (nativeTwistHomotopy q (q-1) rfl (v 3)))+
    tailLinear R q (nativeTwistHomotopy (q+1) q (by omega) ((U1 R).X.d q (q+1) v 3))=_
  rw [u1_d_tail R (q-1) q (by omega),u1_d_last R q (q+1) rfl]
  funext t
  fin_cases t
  · exact add_zero _
  · exact add_zero _
  · exact add_zero _
  · change qDifferential (q-1) q (nativeTwistHomotopy q (q-1) rfl (v 3))+
      nativeTwistHomotopy (q+1) q (by omega) (qDifferential q (q+1) (v 3))=v 3
    exact native_twist_contraction q (v 3)

def tailProjection : (U1 R).X ⟶ (U1 R).X := 𝟙 (U1 R).X-tailBoundary R

theorem tailProjection_last (q : ℤ) (v : (U1 R).X.X q) : (tailProjection R).f q v 3=0 := by
  change v 3-(tailBoundary R).f q v 3=0
  rw [tailBoundary_f]
  exact sub_self _

end
end MaoLuA1Diagonal
