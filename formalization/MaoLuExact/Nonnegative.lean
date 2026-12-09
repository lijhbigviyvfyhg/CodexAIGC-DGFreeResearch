import MaoLuCY

namespace MaoLuExact
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def Nonnegative (K : DGAlgebra.Complex R) : Prop := ∀ q : ℤ, q<0 → ∀ x : K.X q, x=0

theorem tensor_nonnegative {K L : DGAlgebra.Complex R} (hK : Nonnegative K) (hL : Nonnegative L) :
    Nonnegative (K ⊗ L) := by
  intro q hq
  apply tensor_induction K L q (fun x => x=0)
  · rfl
  · intro x y hx hy
    rw [hx,hy,add_zero]
  · intro s x hx
    rw [hx,smul_zero]
  · intro i j h a b
    by_cases hi : i<0
    · rw [hK i hi a,tmul_zero_left]
    · rw [hL j (by omega) b,tmul_zero_right]

theorem enveloping_nonnegative (A : DGAlgebra.Algebra R) (hA : Nonnegative A.X) :
    Nonnegative (enveloping A A).X := tensor_nonnegative hA hA

theorem finiteCell_nonnegative {E : DGAlgebra.Algebra R} {n : ℕ}
    (S : FiniteCellData E n) (hE : Nonnegative E.X) : Nonnegative S.source.X := by
  intro q hq v
  funext j
  exact hE q hq (v j)

theorem finiteHom_nonnegative {E : DGAlgebra.Algebra R} {n : ℕ}
    (S : FiniteCellData E n) (hE : Nonnegative E.X) :
    Nonnegative (homRightModule (Bimod.regular E) S.source).X := by
  intro q hq f
  apply (S.homBasisEquiv (regularModule E) q).injective
  rw [map_zero]
  funext j
  exact hE q hq ((S.homBasisEquiv (regularModule E) q) f j)

theorem nonnegative_exactAt {K : DGAlgebra.Complex R} (hK : Nonnegative K)
    (q : ℤ) (hq : q<0) : K.ExactAt q := by
  rw [K.exactAt_iff' (q-1) q (q+1) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro x _
  refine ⟨0,?_⟩
  change K.d (q-1) q 0=x
  rw [map_zero,hK q hq x]

theorem quasiIsoAt_negative {K L : DGAlgebra.Complex R} (f : K ⟶ L)
    (hK : Nonnegative K) (hL : Nonnegative L) (q : ℤ) (hq : q<0) : QuasiIsoAt f q :=
  (quasiIsoAt_iff_exactAt f q (nonnegative_exactAt hK q hq)).2 (nonnegative_exactAt hL q hq)

theorem paper_nonnegative (R : Type) [CommRing R] (D : MaoLuDG.DGData R) :
    Nonnegative (MaoLuExt.dgAlgebra D).X := by
  intro q hq x
  apply Subtype.ext
  exact x.property.2 hq

theorem diagonalAugmentation1_quasiIsoAt_negative (R : Type) [CommRing R]
    (q : ℤ) (hq : q<0) : QuasiIsoAt (diagonalAugmentation1 R).hom q :=
  quasiIsoAt_negative _
    (finiteCell_nonnegative (MaoLuCY.pairCellData (diagonalCoefficients1 R))
      (enveloping_nonnegative (MaoLuExt.dgAlgebra (MaoLuDG.data1 R)) (paper_nonnegative R _)))
    (paper_nonnegative R _) q hq

theorem diagonalAugmentation2_quasiIsoAt_negative (R : Type) [CommRing R]
    (q : ℤ) (hq : q<0) : QuasiIsoAt (diagonalAugmentation2 R).hom q :=
  quasiIsoAt_negative _
    (finiteCell_nonnegative (MaoLuCY.tripleCellData (diagonalCoefficients2 R))
      (enveloping_nonnegative (MaoLuExt.dgAlgebra (MaoLuDG.data2 R)) (paper_nonnegative R _)))
    (paper_nonnegative R _) q hq

end
end MaoLuExact
