import MaoLuDual.VectorCochains
import MaoLuDual.RegularRightOperators

namespace MaoLuDual
open CategoryTheory HomologicalComplex MaoLuBimod DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem operatorMaurerPair_dz_v {E : DGAlgebra.Algebra R} (c : OperatorMaurerPair E)
    (p : ℤ) (x : E.X.X p) :
    (regularModule E).X.d (p+1) (p+1+1) (c.z.val.v p (p+1) rfl x)+
      c.z.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) x)=0 := by
  have he := congrArg (fun f : E.X.X p ⟶ E.X.X (p+1+1) => f x)
    (Cochain.congr_v c.dz p (p+1+1) (by omega))
  change (δ 1 2 c.z.val).v p (p+1+1) (by omega) x=0 at he
  rw [cochainDifferentialOne_apply] at he
  exact he

theorem operatorMaurerPair_da_v {E : DGAlgebra.Algebra R} (c : OperatorMaurerPair E)
    (p : ℤ) (x : E.X.X p) :
    (regularModule E).X.d (p+1) (p+1+1) (c.a.val.v p (p+1) rfl x)+
      c.a.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) x)+
      c.z.val.v (p+1) (p+1+1) rfl (c.z.val.v p (p+1) rfl x)=0 := by
  have he := congrArg (fun f : E.X.X p ⟶ E.X.X (p+1+1) => f x)
    (Cochain.congr_v c.da p (p+1+1) (by omega))
  rw [Cochain.add_v,Cochain.comp_v _ _ (show (1:ℤ)+1=2 by omega)
    p (p+1) (p+1+1) rfl rfl] at he
  change (δ 1 2 c.a.val).v p (p+1+1) (by omega) x+
    c.z.val.v (p+1) (p+1+1) rfl (c.z.val.v p (p+1) rfl x)=0 at he
  rw [cochainDifferentialOne_apply] at he
  exact he

theorem operatorMaurerTriple_db_v {E : DGAlgebra.Algebra R} (c : OperatorMaurerTriple E)
    (p : ℤ) (x : E.X.X p) :
    (regularModule E).X.d (p+1) (p+1+1) (c.b.val.v p (p+1) rfl x)+
      c.b.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) x)+
      c.z.val.v (p+1) (p+1+1) rfl (c.a.val.v p (p+1) rfl x)+
      c.a.val.v (p+1) (p+1+1) rfl (c.z.val.v p (p+1) rfl x)=0 := by
  have he := congrArg (fun f : E.X.X p ⟶ E.X.X (p+1+1) => f x)
    (Cochain.congr_v c.db p (p+1+1) (by omega))
  rw [Cochain.add_v,Cochain.add_v,
    Cochain.comp_v _ _ (show (1:ℤ)+1=2 by omega) p (p+1) (p+1+1) rfl rfl,
    Cochain.comp_v _ _ (show (1:ℤ)+1=2 by omega) p (p+1) (p+1+1) rfl rfl] at he
  change (δ 1 2 c.b.val).v p (p+1+1) (by omega) x+
      c.z.val.v (p+1) (p+1+1) rfl (c.a.val.v p (p+1) rfl x)+
      c.a.val.v (p+1) (p+1+1) rfl (c.z.val.v p (p+1) rfl x)=0 at he
  rw [cochainDifferentialOne_apply] at he
  exact he

theorem vectorPerturbation3_MC {E : DGAlgebra.Algebra R} (c : OperatorMaurerPair E) :
    δ 1 2 (vectorPerturbation3 E c.z c.a).val+
      (vectorPerturbation3 E c.z c.a).val.comp (n₁₂:=2) (vectorPerturbation3 E c.z c.a).val (by omega)=0 := by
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
  change (regularVectorModule E 3).X.d (p+1) (p+1+1)
        ((vectorPerturbation3 E c.z c.a).val.v p (p+1) rfl v)+
      (vectorPerturbation3 E c.z c.a).val.v (p+1) (p+1+1) rfl
        ((regularVectorModule E 3).X.d p (p+1) v)+
      (vectorPerturbation3 E c.z c.a).val.v (p+1) (p+1+1) rfl
        ((vectorPerturbation3 E c.z c.a).val.v p (p+1) rfl v)=0
  simp only [vectorPerturbation3_v]
  funext t
  fin_cases t
  · change (regularModule E).X.d (p+1) (p+1+1)
        (c.z.val.v p (p+1) rfl (v 1)+c.a.val.v p (p+1) rfl (v 2))+
      (c.z.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) (v 1))+
        c.a.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) (v 2)))+
      (c.z.val.v (p+1) (p+1+1) rfl (c.z.val.v p (p+1) rfl (v 2))+
        c.a.val.v (p+1) (p+1+1) rfl 0)=0
    rw [map_add,map_zero,add_zero]
    have hz := operatorMaurerPair_dz_v c p (v 1)
    have ha := operatorMaurerPair_da_v c p (v 2)
    convert congrArg₂ (fun x y : (regularModule E).X.X (p+1+1) => x+y) hz ha using 1 <;> abel
  · change (regularModule E).X.d (p+1) (p+1+1) (c.z.val.v p (p+1) rfl (v 2))+
      c.z.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) (v 2))+
      c.z.val.v (p+1) (p+1+1) rfl 0=0
    rw [map_zero,add_zero]
    exact operatorMaurerPair_dz_v c p (v 2)
  · change (regularModule E).X.d (p+1) (p+1+1) 0+0+0=0
    rw [map_zero,add_zero,add_zero]

/-- An actual triangular three-generator DG module, with its square-zero differential proved. -/
def finiteTwisted3 {E : DGAlgebra.Algebra R} (c : OperatorMaurerPair E) : LeftModule E :=
  twistModule (regularVectorModule E 3) (vectorPerturbation3 E c.z c.a) (vectorPerturbation3_MC c)

theorem vectorPerturbation4_MC {E : DGAlgebra.Algebra R} (c : OperatorMaurerTriple E) :
    δ 1 2 (vectorPerturbation4 E c.z c.a c.b).val+
      (vectorPerturbation4 E c.z c.a c.b).val.comp (n₁₂:=2)
        (vectorPerturbation4 E c.z c.a c.b).val (by omega)=0 := by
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
        ((vectorPerturbation4 E c.z c.a c.b).val.v p (p+1) rfl v)+
      (vectorPerturbation4 E c.z c.a c.b).val.v (p+1) (p+1+1) rfl
        ((regularVectorModule E 4).X.d p (p+1) v)+
      (vectorPerturbation4 E c.z c.a c.b).val.v (p+1) (p+1+1) rfl
        ((vectorPerturbation4 E c.z c.a c.b).val.v p (p+1) rfl v)=0
  simp only [vectorPerturbation4_v]
  funext t
  fin_cases t
  · change (regularModule E).X.d (p+1) (p+1+1)
        (c.z.val.v p (p+1) rfl (v 1)+c.a.val.v p (p+1) rfl (v 2)+c.b.val.v p (p+1) rfl (v 3))+
      (c.z.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) (v 1))+
        c.a.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) (v 2))+
        c.b.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) (v 3)))+
      (c.z.val.v (p+1) (p+1+1) rfl
          (c.z.val.v p (p+1) rfl (v 2)+c.a.val.v p (p+1) rfl (v 3))+
        c.a.val.v (p+1) (p+1+1) rfl (c.z.val.v p (p+1) rfl (v 3))+
        c.b.val.v (p+1) (p+1+1) rfl 0)=0
    simp only [map_add,map_zero,add_zero]
    have hz := operatorMaurerPair_dz_v c.toOperatorMaurerPair p (v 1)
    have ha := operatorMaurerPair_da_v c.toOperatorMaurerPair p (v 2)
    have hb := operatorMaurerTriple_db_v c p (v 3)
    have hsum := congrArg₂ (fun x y : (regularModule E).X.X (p+1+1) => x+y)
      (congrArg₂ (fun x y : (regularModule E).X.X (p+1+1) => x+y) hz ha) hb
    simp only [add_zero,zero_add] at hsum
    convert hsum using 1 <;> abel
  · change (regularModule E).X.d (p+1) (p+1+1)
        (c.z.val.v p (p+1) rfl (v 2)+c.a.val.v p (p+1) rfl (v 3))+
      (c.z.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) (v 2))+
        c.a.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) (v 3)))+
      (c.z.val.v (p+1) (p+1+1) rfl (c.z.val.v p (p+1) rfl (v 3))+
        c.a.val.v (p+1) (p+1+1) rfl 0)=0
    rw [map_add,map_zero,add_zero]
    have hz := operatorMaurerPair_dz_v c.toOperatorMaurerPair p (v 2)
    have ha := operatorMaurerPair_da_v c.toOperatorMaurerPair p (v 3)
    convert congrArg₂ (fun x y : (regularModule E).X.X (p+1+1) => x+y) hz ha using 1 <;> abel
  · change (regularModule E).X.d (p+1) (p+1+1) (c.z.val.v p (p+1) rfl (v 3))+
      c.z.val.v (p+1) (p+1+1) rfl ((regularModule E).X.d p (p+1) (v 3))+
      c.z.val.v (p+1) (p+1+1) rfl 0=0
    rw [map_zero,add_zero]
    exact operatorMaurerPair_dz_v c.toOperatorMaurerPair p (v 3)
  · change (regularModule E).X.d (p+1) (p+1+1) 0+0+0=0
    rw [map_zero,add_zero,add_zero]

/-- An actual triangular four-generator DG module, with its square-zero differential proved. -/
def finiteTwisted4 {E : DGAlgebra.Algebra R} (c : OperatorMaurerTriple E) : LeftModule E :=
  twistModule (regularVectorModule E 4) (vectorPerturbation4 E c.z c.a c.b) (vectorPerturbation4_MC c)

/-- The concrete three-generator diagonal candidate; augmentation and exactness are separate. -/
def diagonalCandidate1 (R : Type) [CommRing R] :
    LeftModule (enveloping (MaoLuExt.dgAlgebra (MaoLuDG.data1 R)) (MaoLuExt.dgAlgebra (MaoLuDG.data1 R))) :=
  finiteTwisted3 (operatorMaurerPair (diagonalCoefficients1 R))

/-- The concrete four-generator diagonal candidate; augmentation and exactness are separate. -/
def diagonalCandidate2 (R : Type) [CommRing R] :
    LeftModule (enveloping (MaoLuExt.dgAlgebra (MaoLuDG.data2 R)) (MaoLuExt.dgAlgebra (MaoLuDG.data2 R))) :=
  finiteTwisted4 (operatorMaurerTriple (diagonalCoefficients2 R))

end
end MaoLuDual
