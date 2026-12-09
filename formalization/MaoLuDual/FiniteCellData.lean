import MaoLuDual.FiniteTwisted
import MaoLuDual.RegularVectorHom

namespace MaoLuDual
open CategoryTheory HomologicalComplex MaoLuBimod DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]

/-- A genuine finite free graded module with a differential lowering a degree-zero semibasis. -/
structure FiniteCellData (E : DGAlgebra.Algebra R) (n : ℕ) where
  perturbation : aLinearCochains (regularVectorModule E n) (regularVectorModule E n) 1
  mc : δ 1 2 perturbation.val+perturbation.val.comp (n₁₂:=2) perturbation.val (by omega)=0
  lower : ∀ j t : Fin n, j.val≤t.val →
    perturbation.val.v 0 1 (by omega) (regularVectorBasis E n j) t=0

def finiteCellData3 {E : DGAlgebra.Algebra R} (c : OperatorMaurerPair E) : FiniteCellData E 3 where
  perturbation := vectorPerturbation3 E c.z c.a
  mc := vectorPerturbation3_MC c
  lower j t ht := by
    rw [vectorPerturbation3_v]
    fin_cases j <;> fin_cases t <;>
      simp_all [regularVectorBasis,Pi.single_apply,map_zero]

def finiteCellData4 {E : DGAlgebra.Algebra R} (c : OperatorMaurerTriple E) : FiniteCellData E 4 where
  perturbation := vectorPerturbation4 E c.z c.a c.b
  mc := vectorPerturbation4_MC c
  lower j t ht := by
    rw [vectorPerturbation4_v]
    fin_cases j <;> fin_cases t <;>
      simp_all [regularVectorBasis,Pi.single_apply,map_zero]

namespace FiniteCellData
variable {E : DGAlgebra.Algebra R} {n : ℕ} (S : FiniteCellData E n)

def source : LeftModule E := twistModule (regularVectorModule E n) S.perturbation S.mc

def evaluateBasis (N : LeftModule E) (r : ℤ) :
    aLinearCochains S.source N r →ₗ[R] (Fin n → N.X.X r) :=
  (vectorEvaluateBasis E n N r).comp
    (twistHomLinearEquiv (regularVectorModule E n) S.perturbation S.mc N r).toLinearMap

@[simp] theorem evaluateBasis_apply (N : LeftModule E) (r : ℤ)
    (f : aLinearCochains S.source N r) (j : Fin n) :
    S.evaluateBasis N r f j=f.val.v 0 r (zero_add r) (regularVectorBasis E n j) := rfl

def fromBasis (N : LeftModule E) (r : ℤ) (u : Fin n → N.X.X r) : aLinearCochains S.source N r :=
  (twistHomLinearEquiv (regularVectorModule E n) S.perturbation S.mc N r).symm
    (vectorFromBasis E n N r u)

@[simp] theorem fromBasis_v (N : LeftModule E) (r p q : ℤ) (h : p+r=q)
    (u : Fin n → N.X.X r) (v : Fin n → E.X.X p) :
    (S.fromBasis N r u).val.v p q h v=
      (r*p).negOnePow • ∑ t : Fin n, homogeneousAction N p r q h (v t) (u t) := rfl

def homBasisEquiv (N : LeftModule E) (r : ℤ) :
    aLinearCochains S.source N r ≃ₗ[R] (Fin n → N.X.X r) :=
  (twistHomLinearEquiv (regularVectorModule E n) S.perturbation S.mc N r).trans
    (vectorHomBasisEquiv E n N r)

@[simp] theorem evaluate_fromBasis (N : LeftModule E) (r : ℤ) (u : Fin n → N.X.X r) :
    S.evaluateBasis N r (S.fromBasis N r u)=u := vectorEvaluate_fromBasis E n N r u

theorem from_evaluateBasis (N : LeftModule E) (r : ℤ) (f : aLinearCochains S.source N r) :
    S.fromBasis N r (S.evaluateBasis N r f)=f := by
  apply (twistHomLinearEquiv (regularVectorModule E n) S.perturbation S.mc N r).injective
  exact vectorFrom_evaluateBasis E n N r _

theorem basis_d (j : Fin n) :
    S.source.X.d 0 1 (regularVectorBasis E n j)=
      S.perturbation.val.v 0 1 (by omega) (regularVectorBasis E n j) := by
  change (twistComplex (regularVectorModule E n) S.perturbation S.mc).d 0 1
    (regularVectorBasis E n j)=_
  rw [twistComplex_d _ _ _ 0 1 (by omega)]
  have hz : (regularVectorModule E n).X.d 0 1 (regularVectorBasis E n j)=0 := by
    funext t
    change E.X.d 0 1 (regularVectorBasis E n j t)=0
    by_cases ht : t=j
    · subst t
      rw [regularVectorBasis,Pi.single_eq_same,unitElem_closed]
    · rw [regularVectorBasis,Pi.single_eq_of_ne ht,map_zero]
  change (regularVectorModule E n).X.d 0 1 (regularVectorBasis E n j)+
    S.perturbation.val.v 0 1 (by omega) (regularVectorBasis E n j)=_
  rw [hz,zero_add]

theorem basis_d_lower (j t : Fin n) (h : j.val≤t.val) :
    S.source.X.d 0 1 (regularVectorBasis E n j) t=0 := by
  rw [S.basis_d]
  exact S.lower j t h

end FiniteCellData
end
end MaoLuDual
