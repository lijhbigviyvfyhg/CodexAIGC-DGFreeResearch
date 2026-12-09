import MaoLuDual.FiniteAugmentation

namespace MaoLuDual
open CategoryTheory HomologicalComplex MaoLuBimod DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem finiteTwisted3_d_first {E : DGAlgebra.Algebra R} (c : OperatorMaurerPair E)
    (p q : ℤ) (h : p+1=q) (v : E.X.X p) :
    (finiteTwisted3 c).X.d p q (Pi.single 0 v)=
      (Pi.single 0 (E.X.d p q v) : Fin 3 → E.X.X q) := by
  change (twistComplex (regularVectorModule E 3) (vectorPerturbation3 E c.z c.a)
    (vectorPerturbation3_MC c)).d p q (Pi.single 0 v)=_
  rw [twistComplex_d _ _ _ p q h]
  have hz : (vectorPerturbation3 E c.z c.a).val.v p q h (Pi.single 0 v)=0 := by
    rw [vectorPerturbation3_v]
    simp [Pi.single_apply,map_zero]
    funext t
    fin_cases t <;> rfl
  change (regularVectorModule E 3).X.d p q (Pi.single 0 v)+
    (vectorPerturbation3 E c.z c.a).val.v p q h (Pi.single 0 v)=_
  rw [hz,add_zero]
  funext t
  change E.X.d p q ((Pi.single 0 v : Fin 3 → E.X.X p) t)=
    (Pi.single 0 (E.X.d p q v) : Fin 3 → E.X.X q) t
  fin_cases t <;> simp [Pi.single_apply,map_zero]

theorem finiteTwisted4_d_first {E : DGAlgebra.Algebra R} (c : OperatorMaurerTriple E)
    (p q : ℤ) (h : p+1=q) (v : E.X.X p) :
    (finiteTwisted4 c).X.d p q (Pi.single 0 v)=
      (Pi.single 0 (E.X.d p q v) : Fin 4 → E.X.X q) := by
  change (twistComplex (regularVectorModule E 4) (vectorPerturbation4 E c.z c.a c.b)
    (vectorPerturbation4_MC c)).d p q (Pi.single 0 v)=_
  rw [twistComplex_d _ _ _ p q h]
  have hz : (vectorPerturbation4 E c.z c.a c.b).val.v p q h (Pi.single 0 v)=0 := by
    rw [vectorPerturbation4_v]
    simp [Pi.single_apply,map_zero]
    funext t
    fin_cases t <;> rfl
  change (regularVectorModule E 4).X.d p q (Pi.single 0 v)+
    (vectorPerturbation4 E c.z c.a c.b).val.v p q h (Pi.single 0 v)=_
  rw [hz,add_zero]
  funext t
  change E.X.d p q ((Pi.single 0 v : Fin 4 → E.X.X p) t)=
    (Pi.single 0 (E.X.d p q v) : Fin 4 → E.X.X q) t
  fin_cases t <;> simp [Pi.single_apply,map_zero]

end
end MaoLuDual
