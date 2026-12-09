import MaoLuKoszulCoalgebras.DualTruncatedCoalgebras
import Mathlib.RingTheory.Coalgebra.Hom

namespace MaoLuKoszulCoalgebras
open Module
open scoped TensorProduct
noncomputable section
variable {k C : Type} [Field k] [AddCommGroup C] [Module k C]

def coaugmentationLinear (g : C) : k →ₗ[k] C where
  toFun r := r • g
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

@[simp] theorem coaugmentationLinear_apply (g : C) (r : k) :
    coaugmentationLinear g r=r • g := rfl

/-- An actual group-like element gives an actual native coalgebra homomorphism. -/
def coaugmentationOfGroupLike [Coalgebra k C] (g : C)
    (hε : Coalgebra.counit g=(1:k))
    (hΔ : Coalgebra.comul g=g⊗ₜ[k]g) : k →ₗc[k] C where
  toLinearMap := coaugmentationLinear g
  counit_comp := by
    ext r
    simp [hε]
  map_comp_comul := by
    ext r
    simp [hΔ,TensorProduct.smul_tmul,TensorProduct.tmul_smul]

variable (k : Type) [Field k]

def dualTruncatedCoaugmentationLinear (n : ℕ) [NeZero n] : k→ₗ[k]DualTruncated k n :=
  coaugmentationLinear (dualTruncatedBasis k n 0)

def dualTruncatedCoaugmentation3 : k→ₗc[k]DualTruncated k 3 :=
  coaugmentationOfGroupLike (dualTruncatedBasis k 3 0)
    (dualTruncatedCounit_basis k 3 0) (comul3_zero k)

def dualTruncatedCoaugmentation4 : k→ₗc[k]DualTruncated k 4 :=
  coaugmentationOfGroupLike (dualTruncatedBasis k 4 0)
    (dualTruncatedCounit_basis k 4 0) (comul4_zero k)

theorem coaugmentation3_linear : (dualTruncatedCoaugmentation3 k).toLinearMap=
    dualTruncatedCoaugmentationLinear k 3 := rfl

theorem coaugmentation4_linear : (dualTruncatedCoaugmentation4 k).toLinearMap=
    dualTruncatedCoaugmentationLinear k 4 := rfl

end
end MaoLuKoszulCoalgebras
