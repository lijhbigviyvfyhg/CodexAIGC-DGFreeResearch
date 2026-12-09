import MaoLuFreeDiagonal.NativeParity

namespace MaoLuFreeDiagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuExact
open scoped TensorProduct
noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 250000

theorem envelopingLeftMap_unit_tmul (A : DGAlgebra.Algebra R) (n : ℤ) (x : A.X.X n) :
    (envelopingLeftMap A A).hom.f n x=
      tmul A.X A.X n 0 n (add_zero n) x (unitElem A) := by
  have ht := envelopingLeftRight_tmul A A n 0 n (add_zero n) x (unitElem A)
  have hu := mon_hom_unitElem (envelopingRightMap A A)
  rw [unitElem_opposite] at hu
  rw [hu,mulElem_unit_right] at ht
  exact ht

theorem envelopingRightMap_unit_tmul (A : DGAlgebra.Algebra R) (n : ℤ) (x : A.X.X n) :
    (envelopingRightMap A A).hom.f n x=
      tmul A.X A.X 0 n n (zero_add n) (unitElem A) x := by
  have ht := envelopingLeftRight_tmul A A 0 n n (zero_add n) (unitElem A) x
  have hu := mon_hom_unitElem (envelopingLeftMap A A)
  rw [hu,mulElem_unit_left] at ht
  exact ht

theorem regularRightOperator_odd_tmul (A : DGAlgebra.Algebra R) (x : A.X.X 1)
    (i j p q : ℤ) (hp : i+j=p) (h : p+1=q) (a : A.X.X i) (b : A.X.X j) :
    (regularRightOperator (enveloping A A) 1 (oddDifference A x)).val.v p q h
      (tmul A.X A.X i j p hp a b)=
      i.negOnePow •
        (tmul A.X A.X (i+1) j q (by omega) (mulElem A i 1 (i+1) rfl a x) b-
         tmul A.X A.X i (j+1) q (by omega) a (mulElem A 1 j (j+1) (by omega) x b)) := by
  rw [regularRightOperator_v,oddDifference,mulElem_sub_right,
    envelopingLeftMap_unit_tmul,envelopingRightMap_unit_tmul]
  have hl := MaoLuCY.enveloping_mulElem_general A i j 1 0 p 1 (i+1) j q hp
    (by omega) rfl (by omega) h a b x (unitElem A)
  have hr := MaoLuCY.enveloping_mulElem_general A i j 0 1 p 1 i (j+1) q hp
    (by omega) (by omega) (by omega) h a b (unitElem A) x
  simp only [mul_one,mul_zero,Int.negOnePow_zero,one_mul,mulElem_unit_left,mulElem_unit_right] at hl hr
  rw [hl,hr,← smul_sub,smul_smul]
  have hs : p.negOnePow*j.negOnePow=i.negOnePow := by
    rw [← Int.negOnePow_add,Int.negOnePow_eq_iff]
    exact ⟨j,by omega⟩
  rw [one_mul,hs]

theorem paper_mulElem_val (D : DGData R) (i j q : ℤ) (h : i+j=q)
    (a : zAlgPiece R i) (b : zAlgPiece R j) :
    (mulElem (dgAlgebra D) i j q h a b).val=a.val*b.val := by
  change (actionComponent (regularModule (dgAlgebra D)) i j q h (a ⊗ₜ[R] b)).val=_
  rw [algebra_actionComponent]
  rfl

theorem regularRightOperator_underlying (D : DGData R) (g : Fin 3) (p q : ℤ) (h : p+1=q)
    (x : (enveloping (dgAlgebra D) (dgAlgebra D)).X.X p) :
    tensorUnderlying D q
        ((regularRightOperator (enveloping (dgAlgebra D) (dgAlgebra D)) 1
          (oddDifference (dgAlgebra D) (paperGenerator D g))).val.v p q h x)=
      rawBoundaryTerm g (rawSignLeft (tensorUnderlying D p x)) := by
  have he : (tensorUnderlying D q).comp
      ((regularRightOperator (enveloping (dgAlgebra D) (dgAlgebra D)) 1
        (oddDifference (dgAlgebra D) (paperGenerator D g))).val.v p q h).hom=
      (rawBoundaryTerm g).comp (rawSignLeft.comp (tensorUnderlying D p)) := by
    apply tensor_component_ext (K:=(dgAlgebra D).X) (L:=(dgAlgebra D).X)
    intro i j hp a b
    change tensorUnderlying D q
      ((regularRightOperator (enveloping (dgAlgebra D) (dgAlgebra D)) 1
        (oddDifference (dgAlgebra D) (paperGenerator D g))).val.v p q h
          (tmul (dgAlgebra D).X (dgAlgebra D).X i j p hp a b))=_
    rw [regularRightOperator_odd_tmul,linear_map_units,map_sub,tensorUnderlying_tmul,tensorUnderlying_tmul]
    rw [paper_mulElem_val,paper_mulElem_val]
    change _=rawBoundaryTerm g (rawSignLeft (tensorUnderlying D p
      (tmul (dgAlgebra D).X (dgAlgebra D).X i j p hp a b)))
    rw [tensorUnderlying_tmul,rawSignLeft_tmul,sign_zDegree a.property,
      ← TensorProduct.smul_tmul',linear_map_units,rawBoundaryTerm_tmul]
    rfl
  exact LinearMap.congr_fun he x

theorem nativeSignedBoundary_eq_operators (D : DGData R) (p q : ℤ) (h : p+1=q)
    (v : Fin 3 → (enveloping (dgAlgebra D) (dgAlgebra D)).X.X p) :
    nativeSignedBoundary D p q h v=
      ∑ g : Fin 3, (regularRightOperator (enveloping (dgAlgebra D) (dgAlgebra D)) 1
        (oddDifference (dgAlgebra D) (paperGenerator D g))).val.v p q h (v g) := by
  apply tensorUnderlying_injective D q
  change tensorUnderlying D q (nativeBoundary D p q h (nativeParityCoefficients D p v))=_
  rw [nativeBoundary_underlying]
  change (∑ g : Fin 3, rawBoundaryTerm g (tensorUnderlying D p (nativeParity D p (v g))))=
    tensorUnderlying D q (∑ g : Fin 3,
      (regularRightOperator (enveloping (dgAlgebra D) (dgAlgebra D)) 1
        (oddDifference (dgAlgebra D) (paperGenerator D g))).val.v p q h (v g))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [nativeParity_underlying,regularRightOperator_underlying]

end
end MaoLuFreeDiagonal
