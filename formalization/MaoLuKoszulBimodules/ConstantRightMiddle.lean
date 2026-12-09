import MaoLuRightActions.ConstantMiddle

namespace MaoLuKoszulBimodules
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual
open MaoLuBimod MaoLuRightActions
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]

theorem constant_right_middle_of_elements (A : DGAlgebra.Algebra k) (K : Complex k)
    (L : A.X⊗K⟶K) (T : K⊗(constantAlgebra (R := k) E).X⟶K)
    (hLT : ∀ (i j q : ℤ) (h : i+j=q) (a : A.X.X i) (m : K.X j)
      (b : (constantAlgebra (R := k) E).X.X 0),
      T.f q (tmul K (constantAlgebra E).X q 0 q (add_zero q)
        (L.f q (tmul A.X K i j q h a m)) b)=
      L.f q (tmul A.X K i j q h a
        (T.f j (tmul K (constantAlgebra E).X j 0 j (add_zero j) m b)))) :
    L ▷ (constantAlgebra E).X≫T=
      (α_ A.X K (constantAlgebra E).X).hom≫A.X◁T≫L := by
  apply tensor3_hom_ext
  intro i j s q h a m b
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerRight,
    tmul_assoc_hom',tmul_whiskerLeft]
  by_cases hs : s=0
  · subst s
    rw [tmul_apply_left_congr A.X K (constantAlgebra E).X K L
      i j 0 (i+j) q q (by omega) rfl (by omega) a m b,
      tmul_apply_right_congr A.X K (constantAlgebra E).X K T
      i j 0 (j+0) j q (by omega) rfl (add_zero j) a m b]
    exact hLT i j q (by omega) a m b
  · have hb : b=0 := zeroPiece_eq_zero E s hs b
    subst b
    simp

end
end MaoLuKoszulBimodules
