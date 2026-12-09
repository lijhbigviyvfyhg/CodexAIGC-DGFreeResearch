import MaoLuDual.TensorPairExt

namespace MaoLuDual
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod
open scoped Mon_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 200000

theorem tensor_mulElem_reindex (A B : DGAlgebra.Algebra R)
    (i j k l p s q : ℤ) (hp : i+k=p) (hs : j+l=s) (h : i+j+(k+l)=q)
    (a : A.X.X i) (b : B.X.X j) (c : A.X.X k) (d : B.X.X l) :
    mulElem (A ⊗ B) (i+j) (k+l) q h
      (tmul A.X B.X i j (i+j) rfl a b) (tmul A.X B.X k l (k+l) rfl c d)=
      (j*k).negOnePow • tmul A.X B.X p s q (by omega)
        (mulElem A i k p hp a c) (mulElem B j l s hs b d) := by
  have ep : p=i+k := hp.symm
  have es : s=j+l := hs.symm
  cases ep
  cases es
  exact tensor_mulElem A B i j k l q h a b c d

theorem opposite_tensor_pure (A B : DGAlgebra.Algebra R)
    (i j k l q : ℤ) (h : i+j+(k+l)=q)
    (a : A.X.X i) (b : B.X.X j) (c : A.X.X k) (d : B.X.X l) :
    mulElem (opposite (A ⊗ B)) (i+j) (k+l) q h
      (tmul A.X B.X i j (i+j) rfl a b) (tmul A.X B.X k l (k+l) rfl c d)=
    mulElem (opposite A ⊗ opposite B) (i+j) (k+l) q h
      (tmul A.X B.X i j (i+j) rfl a b) (tmul A.X B.X k l (k+l) rfl c d) := by
  have hl := opposite_mulElem (A ⊗ B) (i+j) (k+l) q h
    (tmul A.X B.X i j (i+j) rfl a b) (tmul A.X B.X k l (k+l) rfl c d)
  have hm := tensor_mulElem_reindex A B k l i j (i+k) (j+l) q (by omega) (by omega) (by omega) c d a b
  rw [hm,smul_smul] at hl
  have hr := tensor_mulElem (opposite A) (opposite B) i j k l q h a b c d
  simp only [opposite_X,opposite_mulElem,tmul_units_left,tmul_units_right,smul_smul] at hr
  rw [hl,hr]
  congr 1
  rw [← Int.negOnePow_add,← Int.negOnePow_add,← Int.negOnePow_add,Int.negOnePow_eq_iff]
  exact ⟨i*l,by ring⟩

def algebraMulMap (A : DGAlgebra.Algebra R) : A.X ⊗ A.X ⟶ A.X :=
  @Mon_Class.mul _ _ _ A.X A.mon

theorem opposite_tensor_mul (A B : DGAlgebra.Algebra R) :
    algebraMulMap (opposite (A ⊗ B))=algebraMulMap (opposite A ⊗ opposite B) := by
  apply tensor_pair_hom_ext (K:=A.X) (L:=B.X)
  intro i j k l q h a b c d
  exact opposite_tensor_pure A B i j k l q h a b c d

def algebraUnitMap (A : DGAlgebra.Algebra R) : 𝟙_ (DGAlgebra.Complex.{u,u} R) ⟶ A.X :=
  @Mon_Class.one _ _ _ A.X A.mon

theorem algebraUnitMap_opposite (A : DGAlgebra.Algebra R) :
    algebraUnitMap (opposite A)=algebraUnitMap A := opposite_one A

theorem algebraUnitMap_tensor (A B : DGAlgebra.Algebra R) :
    algebraUnitMap (A ⊗ B)=(λ_ (𝟙_ (DGAlgebra.Complex R))).inv ≫
      (algebraUnitMap A ⊗ₘ algebraUnitMap B) := Mon_.tensorObj_one A B

end
end MaoLuDual
