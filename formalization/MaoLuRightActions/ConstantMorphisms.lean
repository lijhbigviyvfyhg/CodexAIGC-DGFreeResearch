import MaoLuRightActions.ConstantMiddle

namespace MaoLuRightActions
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem constant_left_hom_of_elements (K N : Complex R) (f : K⟶N)
    (L : (constantAlgebra (R := R) S).X⊗K⟶K)
    (L' : (constantAlgebra (R := R) S).X⊗N⟶N)
    (hf : ∀ (q : ℤ) (a : (constantAlgebra (R := R) S).X.X 0) (m : K.X q),
      f.f q (L.f q (tmul (constantAlgebra S).X K 0 q q (zero_add q) a m))=
        L'.f q (tmul (constantAlgebra S).X N 0 q q (zero_add q) a (f.f q m))) :
    L≫f=(constantAlgebra S).X◁f≫L' := by
  apply tensor_hom_ext
  intro i j q hij a m
  by_cases hi : i=0
  · subst i
    have hq : q=j := by omega
    cases hq
    simpa only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerLeft] using hf j a m
  · have ha : a=0 := zeroPiece_eq_zero S i hi a
    subst a
    simp

theorem constant_right_hom_of_elements (K N : Complex R) (f : K⟶N)
    (T : K⊗(constantAlgebra (R := R) S).X⟶K)
    (T' : N⊗(constantAlgebra (R := R) S).X⟶N)
    (hf : ∀ (q : ℤ) (a : (constantAlgebra (R := R) S).X.X 0) (m : K.X q),
      f.f q (T.f q (tmul K (constantAlgebra S).X q 0 q (add_zero q) m a))=
        T'.f q (tmul N (constantAlgebra S).X q 0 q (add_zero q) (f.f q m) a)) :
    T≫f=f▷(constantAlgebra S).X≫T' := by
  apply tensor_hom_ext
  intro i j q hij m a
  by_cases hj : j=0
  · subst j
    have hq : q=i := by omega
    cases hq
    simpa only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerRight] using hf i a m
  · have ha : a=0 := zeroPiece_eq_zero S j hj a
    subst a
    simp

end
end MaoLuRightActions
