import DGAlgebra.ModuleHomotopy

/-! Componentwise tests for signed A-linear cochains of arbitrary degree. -/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

theorem isALinear_iff_components {m : ℤ} (f : Cochain M.X N.X m) :
    IsALinear f ↔ ∀ (i j q : ℤ) (h : i + j + m = q),
      actionComponent M i j (i + j) rfl ≫ f.v (i + j) q (by omega) =
        (m * i).negOnePow • ((A.X.X i ◁ f.v j (j + m) rfl) ≫
          actionComponent N i (j + m) q (by omega)) := by
  constructor
  · intro hf i j q h
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a x
    have hc := Cochain.congr_v (hf i (i + m) rfl a) j q (by omega)
    rw [Cochain.comp_v _ _ rfl j (i + j) q (by omega) (by omega),
      Cochain.units_smul_v,
      Cochain.comp_v _ _ (show m + i = i + m by omega) j (j + m) q rfl (by omega)] at hc
    have he := congrArg (fun g : M.X.X j ⟶ N.X.X q => g x) hc
    simpa [actionCochain, homogeneousAction, TensorProduct.curry_apply,
      ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply] using he
  · intro hf i t hit a
    apply Cochain.ext
    intro p q hpq
    rw [Cochain.comp_v _ _ hit p (i + p) q (by omega) (by omega),
      Cochain.units_smul_v,
      Cochain.comp_v _ _ (show m + i = t by omega) p (p + m) q rfl (by omega)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have he := congrArg (fun g : A.X.X i ⊗ M.X.X p ⟶ N.X.X q => g (a ⊗ₜ[R] x))
      (hf i p q (by omega))
    simpa [actionCochain, homogeneousAction, TensorProduct.curry_apply,
      ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply] using he

end DGAlgebra
