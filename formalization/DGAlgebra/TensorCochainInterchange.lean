import DGAlgebra.TensorLeftCochain

/-! The Koszul interchange law for homogeneous maps in the two tensor factors. -/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R]

theorem tensorCochain_interchange {K L M N : Complex.{u, u} R} {n m k : ℤ}
    (f : Cochain K L n) (g : Cochain M N m) (h : n + m = k) :
    (tensorRightCochain f M).comp (tensorLeftCochain L g) h =
      (m * n).negOnePow •
        (tensorLeftCochain K g).comp (tensorRightCochain f N) (by omega) := by
  apply Cochain.ext
  intro p q hpq
  apply mapBifunctor.hom_ext (K₁ := K) (K₂ := M) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
  intro i j hij
  change i + j = p at hij
  let c : K.X i ⊗ M.X j ⟶ (L ⊗ N).X q :=
    (f.v i (i + n) rfl ▷ M.X j) ≫ (L.X (i + n) ◁ g.v j (j + m) rfl) ≫
      ιTensorObj L N (i + n) (j + m) q (by omega)
  have hleft : ιTensorObj K M i j p hij ≫
      ((tensorRightCochain f M).comp (tensorLeftCochain L g) h).v p q hpq =
      (m * (i + n)).negOnePow • c := by
    dsimp only [c]
    rw [Cochain.comp_v _ _ h p (p + n) q rfl (by omega), ← Category.assoc,
      ι_tensorRightCochain_v _ _ i j p (p + n) (i + n) hij rfl rfl, Category.assoc,
      ι_tensorLeftCochain_v L g (i + n) j (p + n) q (j + m)
        (by omega) (by omega) rfl, Linear.comp_units_smul]
  have hright : ιTensorObj K M i j p hij ≫
      ((tensorLeftCochain K g).comp (tensorRightCochain f N) (show m + n = k by omega)).v
        p q hpq = (m * i).negOnePow • c := by
    dsimp only [c]
    rw [Cochain.comp_v _ _ (show m + n = k by omega) p (p + m) q rfl (by omega),
      ← Category.assoc,
      ι_tensorLeftCochain_v K g i j p (p + m) (j + m) hij rfl rfl,
      Linear.units_smul_comp, Category.assoc,
      ι_tensorRightCochain_v _ _ i (j + m) (p + m) q (i + n) (by omega) (by omega) rfl,
      whisker_exchange_assoc]
  rw [hleft, Cochain.units_smul_v, Linear.comp_units_smul, hright, smul_smul]
  congr 1
  rw [mul_add, Int.negOnePow_add, mul_comm]

end DGAlgebra
