import MaoLuA1Diagonal.NativeTwistHomotopy

namespace MaoLuA1Diagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open CochainComplex.HomComplex
noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 300000

def universalPerturbation (E : DGAlgebra.Algebra R) (c : OperatorMaurerPair E)
    (b : aLinearCochains (regularModule E) (regularModule E) 1) :
    aLinearCochains (regularVectorModule E 4) (regularVectorModule E 4) 1 :=
  vectorEntry E 4 c.z 1 0+vectorEntry E 4 c.a 2 0+vectorEntry E 4 c.z 2 1+
    vectorEntry E 4 b 3 0+vectorEntry E 4 b 3 3

theorem universalPerturbation_v (E : DGAlgebra.Algebra R) (c : OperatorMaurerPair E)
    (b : aLinearCochains (regularModule E) (regularModule E) 1)
    (p q : ℤ) (h : p+1=q) (v : Fin 4 → E.X.X p) :
    (universalPerturbation E c b).val.v p q h v=
      ![c.z.val.v p q h (v 1)+c.a.val.v p q h (v 2)+b.val.v p q h (v 3),
        c.z.val.v p q h (v 2),0,b.val.v p q h (v 3)] := by
  change (vectorEntry E 4 c.z 1 0).val.v p q h v+
    (vectorEntry E 4 c.a 2 0).val.v p q h v+(vectorEntry E 4 c.z 2 1).val.v p q h v+
    (vectorEntry E 4 b 3 0).val.v p q h v+(vectorEntry E 4 b 3 3).val.v p q h v=_
  rw [vectorEntry_v,vectorEntry_v,vectorEntry_v,vectorEntry_v,vectorEntry_v]
  change (fun t : Fin 4 => (Pi.single 0 (c.z.val.v p q h (v 1)) : Fin 4 → E.X.X q) t+
    (Pi.single 0 (c.a.val.v p q h (v 2)) : Fin 4 → E.X.X q) t+
    (Pi.single 1 (c.z.val.v p q h (v 2)) : Fin 4 → E.X.X q) t+
    (Pi.single 0 (b.val.v p q h (v 3)) : Fin 4 → E.X.X q) t+
    (Pi.single 3 (b.val.v p q h (v 3)) : Fin 4 → E.X.X q) t)=_
  funext t
  fin_cases t <;> simp [Pi.single_apply]

theorem single_MC_v {E : DGAlgebra.Algebra R}
    (b : aLinearCochains (regularModule E) (regularModule E) 1)
    (hb : δ 1 2 b.val+b.val.comp (n₁₂:=2) b.val (by omega)=0) (p : ℤ) (x : E.X.X p) :
    (regularModule E).X.d (p+1) (p+1+1) (b.val.v p (p+1) rfl x)+
      b.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) x)+
      b.val.v (p+1) (p+1+1) rfl (b.val.v p (p+1) rfl x)=0 := by
  have he := Cochain.congr_v hb p (p+1+1) (by omega)
  rw [Cochain.add_v,Cochain.comp_v _ _ (show (1:ℤ)+1=2 by omega)
    p (p+1) (p+1+1) rfl rfl] at he
  have hv := congrArg (fun f : E.X.X p ⟶ E.X.X (p+1+1) => f x) he
  change (δ 1 2 b.val).v p (p+1+1) (by omega) x+
    b.val.v (p+1) (p+1+1) rfl (b.val.v p (p+1) rfl x)=0 at hv
  rw [cochainDifferentialOne_apply] at hv
  exact hv

theorem universalPerturbation_MC (E : DGAlgebra.Algebra R) (c : OperatorMaurerPair E)
    (b : aLinearCochains (regularModule E) (regularModule E) 1)
    (hb : δ 1 2 b.val+b.val.comp (n₁₂:=2) b.val (by omega)=0) :
    δ 1 2 (universalPerturbation E c b).val+
      (universalPerturbation E c b).val.comp (n₁₂:=2) (universalPerturbation E c b).val (by omega)=0 := by
  apply Cochain.ext
  intro p q hpq
  obtain rfl : q=p+1+1 := by omega
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  rw [Cochain.add_v,δ_v 1 2 (by omega) _ p (p+1+1) (by omega) (p+1) (p+1) (by omega) rfl,
    Cochain.comp_v _ _ (show (1:ℤ)+1=2 by omega) p (p+1) (p+1+1) rfl rfl]
  have htwo : (2:ℤ).negOnePow=1 := rfl
  rw [htwo,one_smul]
  change (regularVectorModule E 4).X.d (p+1) (p+1+1)
      ((universalPerturbation E c b).val.v p (p+1) rfl v)+
    (universalPerturbation E c b).val.v (p+1) (p+1+1) rfl
      ((regularVectorModule E 4).X.d p (p+1) v)+
    (universalPerturbation E c b).val.v (p+1) (p+1+1) rfl
      ((universalPerturbation E c b).val.v p (p+1) rfl v)=0
  simp only [universalPerturbation_v]
  funext t
  fin_cases t
  · change (regularModule E).X.d (p+1) (p+1+1)
      (c.z.val.v p (p+1) rfl (v 1)+c.a.val.v p (p+1) rfl (v 2)+b.val.v p (p+1) rfl (v 3))+
      (c.z.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) (v 1))+
        c.a.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) (v 2))+
        b.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) (v 3)))+
      (c.z.val.v (p+1) (p+1+1) rfl (c.z.val.v p (p+1) rfl (v 2))+
        c.a.val.v (p+1) (p+1+1) rfl 0+
        b.val.v (p+1) (p+1+1) rfl (b.val.v p (p+1) rfl (v 3)))=0
    simp only [map_add,map_zero,add_zero]
    have hz := operatorMaurerPair_dz_v c p (v 1)
    have ha := operatorMaurerPair_da_v c p (v 2)
    have hbb := single_MC_v b hb p (v 3)
    have he := congrArg₂ (fun x y : E.X.X (p+1+1) => x+y)
      (congrArg₂ (fun x y : E.X.X (p+1+1) => x+y) hz ha) hbb
    simp only [add_zero,zero_add] at he
    convert he using 1 <;> abel
  · change (regularModule E).X.d (p+1) (p+1+1) (c.z.val.v p (p+1) rfl (v 2))+
      c.z.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) (v 2))+
      c.z.val.v (p+1) (p+1+1) rfl 0=0
    rw [map_zero,add_zero]
    exact operatorMaurerPair_dz_v c p (v 2)
  · change (regularModule E).X.d (p+1) (p+1+1) 0+0+0=0
    rw [map_zero,add_zero,add_zero]
  · exact single_MC_v b hb p (v 3)

def universalModule (E : DGAlgebra.Algebra R) (c : OperatorMaurerPair E)
    (b : aLinearCochains (regularModule E) (regularModule E) 1)
    (hb : δ 1 2 b.val+b.val.comp (n₁₂:=2) b.val (by omega)=0) : LeftModule E :=
  twistModule (regularVectorModule E 4) (universalPerturbation E c b) (universalPerturbation_MC E c b hb)

theorem universalModule_d (E : DGAlgebra.Algebra R) (c : OperatorMaurerPair E)
    (b : aLinearCochains (regularModule E) (regularModule E) 1)
    (hb : δ 1 2 b.val+b.val.comp (n₁₂:=2) b.val (by omega)=0)
    (p q : ℤ) (h : p+1=q) (v : Fin 4 → E.X.X p) :
    (universalModule E c b hb).X.d p q v=
      ![(regularModule E).X.d p q (v 0)+c.z.val.v p q h (v 1)+c.a.val.v p q h (v 2)+b.val.v p q h (v 3),
        (regularModule E).X.d p q (v 1)+c.z.val.v p q h (v 2),(regularModule E).X.d p q (v 2),
        (regularModule E).X.d p q (v 3)+b.val.v p q h (v 3)] := by
  change (twistComplex (regularVectorModule E 4) (universalPerturbation E c b)
    (universalPerturbation_MC E c b hb)).d p q v=_
  rw [twistComplex_d _ _ _ p q h]
  change (regularVectorModule E 4).X.d p q v+(universalPerturbation E c b).val.v p q h v=_
  rw [universalPerturbation_v]
  funext t
  fin_cases t
  · change (regularModule E).X.d p q (v 0)+
      (c.z.val.v p q h (v 1)+c.a.val.v p q h (v 2)+b.val.v p q h (v 3))=
      (regularModule E).X.d p q (v 0)+c.z.val.v p q h (v 1)+c.a.val.v p q h (v 2)+b.val.v p q h (v 3)
    abel
  · rfl
  · exact add_zero _
  · rfl

end
end MaoLuA1Diagonal
