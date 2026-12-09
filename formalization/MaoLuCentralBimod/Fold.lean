import MaoLuConstantModules

namespace MaoLuCentralBimod
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuBimod MaoLuConstantModules
open scoped Mon_Class
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem constant_mulElem_val (i j q : ℤ) (h : i+j=q)
    (a : (constantAlgebra (R := R) S).X.X i) (b : (constantAlgebra (R := R) S).X.X j) :
    (mulElem (constantAlgebra (R := R) S) i j q h a b).val=a.val*b.val := by
  change (actionComponent (regularModule (constantAlgebra S)) i j q h (a ⊗ₜ[R] b)).val=_
  rw [constantRegular_component]
  rfl

theorem fold_unit : η[(enveloping (constantAlgebra (R := R) S) (constantAlgebra S)).X] ≫
    multiplication (constantAlgebra S)=η[(constantAlgebra S).X] := by
  let A := constantAlgebra (R := R) S
  change ((λ_ (𝟙_ (Complex R))).inv ≫ (η[A.X] ⊗ₘ η[A.X])) ≫ multiplication A=η[A.X]
  rw [Category.assoc,MonoidalCategory.tensorHom_def,Category.assoc,Mon_Class.mul_one]
  rw [rightUnitor_naturality]
  rw [←unitors_equal]
  simp

theorem fold_mul_pure (i j k l q : ℤ) (h : i+j+(k+l)=q)
    (a : (constantAlgebra (R := R) S).X.X i) (b : (constantAlgebra (R := R) S).X.X j)
    (c : (constantAlgebra (R := R) S).X.X k) (d : (constantAlgebra (R := R) S).X.X l) :
    (multiplication (constantAlgebra (R := R) S)).f q
      (mulElem (enveloping (constantAlgebra S) (constantAlgebra S)) (i+j) (k+l) q h
        (tmul (constantAlgebra S).X (constantAlgebra S).X i j (i+j) rfl a b)
        (tmul (constantAlgebra S).X (constantAlgebra S).X k l (k+l) rfl c d)) =
      mulElem (constantAlgebra S) (i+j) (k+l) q h
        (mulElem (constantAlgebra S) i j (i+j) rfl a b)
        (mulElem (constantAlgebra S) k l (k+l) rfl c d) := by
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j
      by_cases hk : k=0
      · subst k
        by_cases hl : l=0
        · subst l
          have hq : q=0 := by omega
          cases hq
          rw [enveloping_mulElem]
          simp only [zero_mul,Int.negOnePow_zero,one_mul,one_smul]
          change mulElem (constantAlgebra S) 0 0 0 rfl
            (mulElem (constantAlgebra S) 0 0 0 rfl a c)
            (mulElem (constantAlgebra S) 0 0 0 rfl d b)=_
          apply Subtype.ext
          simp only [constant_mulElem_val]
          ring
        · have hd : d=0 := zeroPiece_eq_zero S l hl d
          subst d
          simp [mulElem]
      · have hc : c=0 := zeroPiece_eq_zero S k hk c
        subst c
        simp [mulElem]
    · have hb : b=0 := zeroPiece_eq_zero S j hj b
      subst b
      simp [mulElem]
  · have ha : a=0 := zeroPiece_eq_zero S i hi a
    subst a
    simp [mulElem]

theorem fold_mul : multiplication (enveloping (constantAlgebra (R := R) S) (constantAlgebra S)) ≫
    multiplication (constantAlgebra S)=
      (multiplication (constantAlgebra S) ⊗ₘ multiplication (constantAlgebra S)) ≫
        multiplication (constantAlgebra S) := by
  let A := constantAlgebra (R := R) S
  apply tensor_hom_ext
  intro i j q h x y
  change (multiplication A).f q (mulElem (enveloping A A) i j q h x y)=
    (multiplication A).f q ((multiplication A ⊗ₘ multiplication A).f q
      (tmul (enveloping A A).X (enveloping A A).X i j q h x y))
  have ht : (multiplication A ⊗ₘ multiplication A).f q
      (tmul (enveloping A A).X (enveloping A A).X i j q h x y)=
      tmul A.X A.X i j q h ((multiplication A).f i x) ((multiplication A).f j y) :=
    tmul_map (show (enveloping A A).X ⟶ A.X from multiplication A)
      (show (enveloping A A).X ⟶ A.X from multiplication A) i j q h x y
  rw [ht]
  clear ht
  change (multiplication A).f q (mulElem (enveloping A A) i j q h x y)=
    mulElem A i j q h ((multiplication A).f i x) ((multiplication A).f j y)
  induction x using tensor_induction A.X A.X i with
  | h0 => simp [mulElem]
  | ha x x' hx hx' =>
    simp only [mulElem,tmul_add_left,map_add] at *
    rw [hx,hx']
  | hs s x hx =>
    simp only [mulElem,tmul_smul_left,map_smul] at *
    rw [hx]
  | ht a b hab a' b' =>
    induction y using tensor_induction A.X A.X j with
    | h0 => simp [mulElem]
    | ha y y' hy hy' =>
      simp only [mulElem,tmul_add_right,map_add] at *
      rw [hy,hy']
    | hs s y hy =>
      simp only [mulElem,tmul_smul_right,map_smul] at *
      rw [hy]
    | ht c d hcd c' d' =>
      have ei : i=a+b := hab.symm
      have ej : j=c+d := hcd.symm
      cases ei
      cases ej
      exact fold_mul_pure a b c d q h a' b' c' d'

def envelopingFold : enveloping (constantAlgebra (R := R) S) (constantAlgebra S) ⟶
    constantAlgebra S where
  hom := multiplication (constantAlgebra S)
  is_mon_hom := {one_hom := fold_unit, mul_hom := fold_mul}

end
end MaoLuCentralBimod
