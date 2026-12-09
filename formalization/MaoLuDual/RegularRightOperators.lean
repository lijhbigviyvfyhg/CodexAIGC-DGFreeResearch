import MaoLuDual.DiagonalCoefficients
import MaoLuDual.RightOperators

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]

abbrev regularRightOperator (E : DGAlgebra.Algebra R) (n : ℤ) (x : E.X.X n) :
    aLinearCochains (regularModule E) (regularModule E) n := rightModuleOperator (Bimod.regular E) n x

@[simp] theorem regularRightOperator_zero (E : DGAlgebra.Algebra R) (n : ℤ) :
    regularRightOperator E n 0=0 := by
  have he := rightModuleOperator_smul (Bimod.regular E) n (0:R) (0:E.X.X n)
  simpa only [zero_smul] using he

theorem regularRightOperator_neg (E : DGAlgebra.Algebra R) (n : ℤ) (x : E.X.X n) :
    regularRightOperator E n (-x)= -regularRightOperator E n x := by
  have he := rightModuleOperator_smul (Bimod.regular E) n (-1:R) x
  simpa only [neg_one_smul] using he

theorem regularRightOperator_add (E : DGAlgebra.Algebra R) (n : ℤ) (x y : E.X.X n) :
    regularRightOperator E n (x+y)=regularRightOperator E n x+regularRightOperator E n y :=
  rightModuleOperator_add (Bimod.regular E) n x y

theorem regularRightOperator_δ (E : DGAlgebra.Algebra R) (x : E.X.X 1) :
    δ 1 2 (regularRightOperator E 1 x).val=(regularRightOperator E 2 (E.X.d 1 2 x)).val :=
  congrArg Subtype.val (rightModuleOperator_d (Bimod.regular E) 1 x)

theorem regularRightOperator_v (E : DGAlgebra.Algebra R) (n p q : ℤ) (h : p+n=q)
    (x : E.X.X n) (v : E.X.X p) :
    (regularRightOperator E n x).val.v p q h v=
      (n*p).negOnePow • mulElem E p n q h v x := by
  change (rightOperator (Bimod.regular E) n x).v p q h v=_
  rw [rightOperator_v,opLeftElem]
  rfl

theorem regularRightOperator_postcomp_zero {E : DGAlgebra.Algebra R} {N : LeftModule E}
    (f : regularModule E ⟶ N) (n : ℤ) (x : E.X.X n) (hx : f.hom.f n x=0) :
    (regularRightOperator E n x).val.comp (Cochain.ofHom f.hom) (add_zero n)=0 := by
  apply Cochain.ext
  intro p q h
  rw [Cochain.comp_v _ _ (add_zero n) p q q h (by omega)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change f.hom.f q ((regularRightOperator E n x).val.v p q h v)=0
  rw [regularRightOperator_v,module_map_units]
  have hf := (isModHom_iff_actionComponent f.hom).1 inferInstance p n q h
  have he := congrArg (fun g : E.X.X p ⊗ E.X.X n ⟶ N.X.X q => g (v ⊗ₜ[R] x)) hf
  change f.hom.f q (mulElem E p n q h v x)=homogeneousAction N p n q h v (f.hom.f n x) at he
  rw [hx,map_zero] at he
  rw [he,smul_zero]

theorem regularRightOperator_odd_comp (E : DGAlgebra.Algebra R) (x y : E.X.X 1) :
    (regularRightOperator E 1 x).val.comp (n₁₂:=2) (regularRightOperator E 1 y).val (by omega)=
      -(regularRightOperator E 2 (mulElem E 1 1 2 (by omega) x y)).val := by
  have he := rightModuleOperator_mul (Bimod.regular E) 1 1 2 (by omega) y x
  rw [opposite_mulElem] at he
  have hsign : ((1:ℤ)*1).negOnePow= -1 := rfl
  rw [hsign,Units.neg_smul,one_smul] at he
  exact (congrArg Subtype.val he).trans
    (congrArg Subtype.val (regularRightOperator_neg E 2 (mulElem E 1 1 2 (by omega) x y)))

structure OperatorMaurerPair (E : DGAlgebra.Algebra R) where
  z : aLinearCochains (regularModule E) (regularModule E) 1
  a : aLinearCochains (regularModule E) (regularModule E) 1
  dz : δ 1 2 z.val=0
  da : δ 1 2 a.val+z.val.comp (n₁₂:=2) z.val (by omega)=0

structure OperatorMaurerTriple (E : DGAlgebra.Algebra R) extends OperatorMaurerPair E where
  b : aLinearCochains (regularModule E) (regularModule E) 1
  db : δ 1 2 b.val+a.val.comp (n₁₂:=2) z.val (by omega)+z.val.comp (n₁₂:=2) a.val (by omega)=0

def operatorMaurerPair {E : DGAlgebra.Algebra R} (c : MaurerPair E) : OperatorMaurerPair E where
  z := regularRightOperator E 1 c.z
  a := regularRightOperator E 1 c.a
  dz := by rw [regularRightOperator_δ,c.dz,regularRightOperator_zero]; rfl
  da := by rw [regularRightOperator_δ,c.da,regularRightOperator_odd_comp]; exact add_neg_cancel _

def operatorMaurerTriple {E : DGAlgebra.Algebra R} (c : MaurerTriple E) : OperatorMaurerTriple E where
  toOperatorMaurerPair := operatorMaurerPair c.toMaurerPair
  b := regularRightOperator E 1 c.b
  db := by
    change δ 1 2 (regularRightOperator E 1 c.b).val+
        (regularRightOperator E 1 c.a).val.comp (n₁₂:=2) (regularRightOperator E 1 c.z).val (by omega)+
        (regularRightOperator E 1 c.z).val.comp (n₁₂:=2) (regularRightOperator E 1 c.a).val (by omega)=0
    rw [regularRightOperator_δ,c.db,regularRightOperator_add,
      regularRightOperator_odd_comp,regularRightOperator_odd_comp]
    change ((regularRightOperator E 2 (mulElem E 1 1 2 (by omega) c.a c.z)).val+
      (regularRightOperator E 2 (mulElem E 1 1 2 (by omega) c.z c.a)).val)+
      (-(regularRightOperator E 2 (mulElem E 1 1 2 (by omega) c.a c.z)).val)+
      (-(regularRightOperator E 2 (mulElem E 1 1 2 (by omega) c.z c.a)).val)=0
    abel

end
end MaoLuDual
