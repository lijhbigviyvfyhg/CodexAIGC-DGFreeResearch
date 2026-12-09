import MaoLuCentralBimod.BimoduleScalars

namespace MaoLuRightActions
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem tmul_apply_left_congr (K L N T : Complex R) (f : K⊗L⟶T)
    (i j k p p' q : ℤ) (h : i+j+k=q) (hp : i+j=p) (hp' : i+j=p')
    (a : K.X i) (b : L.X j) (c : N.X k) :
    tmul T N p k q (by omega) (f.f p (tmul K L i j p hp a b)) c=
      tmul T N p' k q (by omega) (f.f p' (tmul K L i j p' hp' a b)) c := by
  have he : p=p' := hp.symm.trans hp'
  cases he
  rfl

theorem tmul_apply_right_congr (K L N T : Complex R) (f : L⊗N⟶T)
    (i j k p p' q : ℤ) (h : i+j+k=q) (hp : j+k=p) (hp' : j+k=p')
    (a : K.X i) (b : L.X j) (c : N.X k) :
    tmul K T i p q (by omega) a (f.f p (tmul L N j k p hp b c))=
      tmul K T i p' q (by omega) a (f.f p' (tmul L N j k p' hp' b c)) := by
  have he : p=p' := hp.symm.trans hp'
  cases he
  rfl

/-- For degree-zero constant algebras, interchange is checked on genuine
degree-zero elements, without unfolding the construction of either action. -/
theorem constant_middle_of_elements (K : Complex R)
    (L : (constantAlgebra (R := R) S).X⊗K⟶K)
    (T : K⊗(constantAlgebra (R := R) S).X⟶K)
    (hLT : ∀ (q : ℤ) (a b : (constantAlgebra (R := R) S).X.X 0) (m : K.X q),
      T.f q (tmul K (constantAlgebra S).X q 0 q (add_zero q)
        (L.f q (tmul (constantAlgebra S).X K 0 q q (zero_add q) a m)) b)=
      L.f q (tmul (constantAlgebra S).X K 0 q q (zero_add q) a
        (T.f q (tmul K (constantAlgebra S).X q 0 q (add_zero q) m b)))) :
    L ▷ (constantAlgebra S).X≫T=
      (α_ (constantAlgebra S).X K (constantAlgebra S).X).hom≫(constantAlgebra S).X◁T≫L := by
  apply tensor3_hom_ext
  intro i j k q h a m b
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerRight,tmul_assoc_hom',tmul_whiskerLeft]
  by_cases hi : i=0
  · subst i
    by_cases hk : k=0
    · subst k
      have hq : q=j := by omega
      cases hq
      rw [tmul_apply_left_congr (constantAlgebra S).X K (constantAlgebra S).X K L
        0 j 0 (0+j) j j h rfl (zero_add j) a m b,
        tmul_apply_right_congr (constantAlgebra S).X K (constantAlgebra S).X K T
        0 j 0 (j+0) j j h rfl (add_zero j) a m b]
      exact hLT j a b m
    · have hb : b=0 := zeroPiece_eq_zero S k hk b
      subst b
      simp
  · have ha : a=0 := zeroPiece_eq_zero S i hi a
    subst a
    simp

end
end MaoLuRightActions
