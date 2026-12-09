import MaoLuFreeDiagonal.TensorUnderlying

namespace MaoLuFreeDiagonal
open MaoLuDG MaoLuResolution
open scoped TensorProduct
noncomputable section
variable {R : Type} [CommRing R]

theorem raw_tensor_word_ext {N : Type} [AddCommGroup N] [Module R N]
    {f g : RawTensor R →ₗ[R] N}
    (h : ∀ u v : List (Fin 3), f (word R u ⊗ₜ[R] word R v)=g (word R u ⊗ₜ[R] word R v)) : f=g := by
  apply TensorProduct.curry_injective
  apply linear_word_ext
  intro u
  apply linear_word_ext
  intro v
  exact h u v

end
end MaoLuFreeDiagonal
