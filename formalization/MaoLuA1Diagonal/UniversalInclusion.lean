import MaoLuA1Diagonal.UniversalPerturbation

namespace MaoLuA1Diagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open CochainComplex.HomComplex
noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 300000

theorem finiteTwisted3_d (E : DGAlgebra.Algebra R) (c : OperatorMaurerPair E)
    (p q : ℤ) (h : p+1=q) (v : Fin 3 → E.X.X p) :
    (finiteTwisted3 c).X.d p q v=
      ![(regularModule E).X.d p q (v 0)+c.z.val.v p q h (v 1)+c.a.val.v p q h (v 2),
        (regularModule E).X.d p q (v 1)+c.z.val.v p q h (v 2),(regularModule E).X.d p q (v 2)] := by
  change (twistComplex (regularVectorModule E 3) (vectorPerturbation3 E c.z c.a)
    (vectorPerturbation3_MC c)).d p q v=_
  rw [twistComplex_d _ _ _ p q h]
  change (regularVectorModule E 3).X.d p q v+(vectorPerturbation3 E c.z c.a).val.v p q h v=_
  rw [vectorPerturbation3_v]
  funext t
  fin_cases t
  · change (regularModule E).X.d p q (v 0)+
      (c.z.val.v p q h (v 1)+c.a.val.v p q h (v 2))=
      (regularModule E).X.d p q (v 0)+c.z.val.v p q h (v 1)+c.a.val.v p q h (v 2)
    abel
  · rfl
  · exact add_zero _

def includeLinear (E : DGAlgebra.Algebra R) (p : ℤ) :
    (Fin 3 → E.X.X p) →ₗ[R] (Fin 4 → E.X.X p) where
  toFun v := ![v 0,v 1,v 2,0]
  map_add' v w := by funext t; fin_cases t <;> simp
  map_smul' r v := by funext t; fin_cases t <;> simp

def truncateLinear (E : DGAlgebra.Algebra R) (p : ℤ) :
    (Fin 4 → E.X.X p) →ₗ[R] (Fin 3 → E.X.X p) where
  toFun v := ![v 0,v 1,v 2]
  map_add' _ _ := by funext t; fin_cases t <;> rfl
  map_smul' _ _ := by funext t; fin_cases t <;> rfl

theorem truncate_include (E : DGAlgebra.Algebra R) (p : ℤ) (v : Fin 3 → E.X.X p) :
    truncateLinear E p (includeLinear E p v)=v := by
  funext t
  fin_cases t <;> rfl

theorem include_truncate (E : DGAlgebra.Algebra R) (p : ℤ) (v : Fin 4 → E.X.X p) (hv : v 3=0) :
    includeLinear E p (truncateLinear E p v)=v := by
  funext t
  fin_cases t
  · rfl
  · rfl
  · rfl
  · exact hv.symm

theorem includeLinear_injective (E : DGAlgebra.Algebra R) (p : ℤ) : Function.Injective (includeLinear E p) := by
  intro v w h
  have he := congrArg (truncateLinear E p) h
  simpa only [truncate_include] using he

def universalInclusion (E : DGAlgebra.Algebra R) (c : OperatorMaurerPair E)
    (b : aLinearCochains (regularModule E) (regularModule E) 1)
    (hb : δ 1 2 b.val+b.val.comp (n₁₂:=2) b.val (by omega)=0) :
    (finiteTwisted3 c).X ⟶ (universalModule E c b hb).X where
  f p := ModuleCat.ofHom (includeLinear E p)
  comm' p q h := by
    change p+1=q at h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change (universalModule E c b hb).X.d p q (includeLinear E p v)=
      includeLinear E q ((finiteTwisted3 c).X.d p q v)
    rw [universalModule_d _ _ _ _ p q h,finiteTwisted3_d _ _ p q h]
    funext t
    fin_cases t <;> simp [includeLinear,map_zero]

end
end MaoLuA1Diagonal
