import MaoLuDPicTwists.AutomorphismHom

namespace MaoLuDPicTwists
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual
noncomputable section
variable (k S : Type) [CommRing k] [Ring S] [Algebra k S]

def constantAutHom : (S ≃ₐ[k] S) →* Aut (constantAlgebra (R := k) S) where
  toFun := constantAlgebraIso
  map_one' := by
    apply Iso.ext
    apply (Mon_.forget (Complex k)).map_injective
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  map_mul' f g := by
    apply Iso.ext
    apply (Mon_.forget (Complex k)).map_injective
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

variable (K : Type) [Field K] (T : Type) [Ring T] [Algebra K T]

def algebraAutPicard : (T ≃ₐ[K] T) →* MaoLuDerivedTensor.DPic (constantAlgebra (R := K) T) :=
  (dgAutPicard (constantAlgebra (R := K) T)).comp (constantAutHom K T)

end
end MaoLuDPicTwists
