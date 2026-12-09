import DGAlgebra.ModuleCochainComponents
import DGAlgebra.GradedAction

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

/-- Perturbing a DG module differential by a signed linear Maurer--Cartan cochain. -/
def twistComplex (M : LeftModule A) (α : aLinearCochains M M 1)
    (hMC : δ 1 2 α.val+α.val.comp (n₁₂:=2) α.val (by omega)=0) : DGAlgebra.Complex R where
  X := M.X.X
  d p q := if h : p+1=q then M.X.d p q+α.val.v p q h else 0
  shape p q h := by change ¬p+1=q at h; simp only [dif_neg h]
  d_comp_d' p q r hpq hqr := by
    change p+1=q at hpq
    change q+1=r at hqr
    subst q
    subst r
    rw [dif_pos (show p+1=p+1 from rfl),dif_pos (show p+1+1=p+1+1 from rfl)]
    have he := Cochain.congr_v hMC p (p+1+1) (by omega)
    rw [Cochain.add_v,δ_v 1 2 (by omega) _ p (p+1+1) (by omega) (p+1) (p+1) (by omega) rfl,
      Cochain.comp_v _ _ (show (1:ℤ)+1=2 by omega) p (p+1) (p+1+1) rfl rfl] at he
    have htwo : (2:ℤ).negOnePow=1 := rfl
    simp only [htwo,one_smul,Cochain.zero_v] at he
    rw [Preadditive.add_comp,Preadditive.comp_add,Preadditive.comp_add,M.X.d_comp_d,
      zero_add]
    convert he using 1 <;> abel

@[simp] theorem twistComplex_d (M : LeftModule A) (α : aLinearCochains M M 1)
    (hMC : δ 1 2 α.val+α.val.comp (n₁₂:=2) α.val (by omega)=0) (p q : ℤ) (h : p+1=q) :
    (twistComplex M α hMC).d p q=M.X.d p q+α.val.v p q h := dif_pos h

def twistGradedAction (M : LeftModule A) (α : aLinearCochains M M 1)
    (hMC : δ 1 2 α.val+α.val.comp (n₁₂:=2) α.val (by omega)=0) : GradedAction A (twistComplex M α hMC) where
  component := actionComponent M
  comm_d i j q h := by
    change actionComponent M i j (i+j) rfl ≫
      (show M.X.X (i+j) ⟶ M.X.X q from (twistComplex M α hMC).d (i+j) q) =
      (A.X.d i (i+1) ▷ M.X.X j) ≫ actionComponent M (i+1) j q (by omega) +
        i.negOnePow • ((A.X.X i ◁
          (show M.X.X j ⟶ M.X.X (j+1) from (twistComplex M α hMC).d j (j+1))) ≫
          actionComponent M i (j+1) q (by omega))
    rw [twistComplex_d M α hMC (i+j) q h,twistComplex_d M α hMC j (j+1) rfl,
      Preadditive.comp_add,actionComponent_comm_d M i j q h]
    have he := (isALinear_iff_components α.val).1 α.property i j q h
    simp only [one_mul] at he
    rw [he,MonoidalPreadditive.whiskerLeft_add,Preadditive.add_comp,smul_add]
    abel
  unit_smul := actionComponent_unit A M
  mul_smul := actionComponent_assoc A M

/-- An actual DG module, with the original graded action and the perturbed differential. -/
def twistModule (M : LeftModule A) (α : aLinearCochains M M 1)
    (hMC : δ 1 2 α.val+α.val.comp (n₁₂:=2) α.val (by omega)=0) : LeftModule A :=
  (twistGradedAction M α hMC).toModule

end
end MaoLuDual
