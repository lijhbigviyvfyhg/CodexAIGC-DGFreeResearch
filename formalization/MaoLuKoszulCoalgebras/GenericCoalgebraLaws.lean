import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

namespace MaoLuKoszulCoalgebras
open Module
open scoped TensorProduct
noncomputable section
variable {k C : Type} [Field k] [AddCommGroup C] [Module k C]

theorem coassoc_of_basis3 (b : Basis (Fin 3) k C) (Δ : C→ₗ[k]C⊗[k]C)
    (h0 : Δ (b 0)=b 0⊗ₜ[k]b 0)
    (h1 : Δ (b 1)=b 0⊗ₜ[k]b 1+b 1⊗ₜ[k]b 0)
    (h2 : Δ (b 2)=b 0⊗ₜ[k]b 2+b 1⊗ₜ[k]b 1+b 2⊗ₜ[k]b 0) :
    TensorProduct.assoc k C C C ∘ₗ Δ.rTensor C ∘ₗ Δ=Δ.lTensor C ∘ₗ Δ := by
  apply b.ext
  intro i
  fin_cases i <;>
    simp [LinearMap.comp_apply,LinearEquiv.coe_coe,h0,h1,h2,
      LinearMap.map_add,LinearEquiv.map_add,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,
      TensorProduct.assoc_tmul,TensorProduct.add_tmul,TensorProduct.tmul_add] <;> abel

theorem coassoc_of_basis4 (b : Basis (Fin 4) k C) (Δ : C→ₗ[k]C⊗[k]C)
    (h0 : Δ (b 0)=b 0⊗ₜ[k]b 0)
    (h1 : Δ (b 1)=b 0⊗ₜ[k]b 1+b 1⊗ₜ[k]b 0)
    (h2 : Δ (b 2)=b 0⊗ₜ[k]b 2+b 1⊗ₜ[k]b 1+b 2⊗ₜ[k]b 0)
    (h3 : Δ (b 3)=b 0⊗ₜ[k]b 3+b 1⊗ₜ[k]b 2+b 2⊗ₜ[k]b 1+b 3⊗ₜ[k]b 0) :
    TensorProduct.assoc k C C C ∘ₗ Δ.rTensor C ∘ₗ Δ=Δ.lTensor C ∘ₗ Δ := by
  apply b.ext
  intro i
  fin_cases i <;>
    simp [LinearMap.comp_apply,LinearEquiv.coe_coe,h0,h1,h2,h3,
      LinearMap.map_add,LinearEquiv.map_add,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,
      TensorProduct.assoc_tmul,TensorProduct.add_tmul,TensorProduct.tmul_add] <;> abel

end
end MaoLuKoszulCoalgebras


