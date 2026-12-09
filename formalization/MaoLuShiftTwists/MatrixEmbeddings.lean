import MaoLuShiftTwists.ProductInjectivity

namespace MaoLuShiftTwists
open CategoryTheory DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuDerivedTensor MaoLuDPicTwists MaoLuCentralBimod MaoLuQuasiIsoPicard MaoLuInvariants MaoLu41
noncomputable section

def integerProductMap {G H : Type} [Monoid G] [Monoid H] (f : G →* H) :
    (Multiplicative ℤ × G) →* (Multiplicative ℤ × H) where
  toFun p := (p.1,f p.2)
  map_one' := Prod.ext rfl f.map_one
  map_mul' p q := Prod.ext rfl (f.map_mul p.2 q.2)

theorem integerProductMap_injective {G H : Type} [Monoid G] [Monoid H] (f : G →* H)
    (hf : Function.Injective f) : Function.Injective (integerProductMap f) := by
  intro p q h
  exact Prod.ext (congrArg (fun x : Multiplicative ℤ × H => x.1) h)
    (hf (congrArg (fun x : Multiplicative ℤ × H => x.2) h))

variable (k : Type) [Field k]

def shiftMatrix1 : (Multiplicative ℤ × G1 k) →* DPic (constantAlgebra (R := k) (Truncated k 3)) :=
  shiftAutPicard.comp (integerProductMap (truncatedAut1 k).toMonoidHom)

def shiftMatrix2 : (Multiplicative ℤ × G2 k) →* DPic (constantAlgebra (R := k) (Truncated k 4)) :=
  shiftAutPicard.comp (integerProductMap (truncatedAut2 k).toMonoidHom)

theorem shiftMatrix1_injective : Function.Injective (shiftMatrix1 k) :=
  shiftAutPicard_injective.comp (integerProductMap_injective _ (truncatedAut1 k).injective)

theorem shiftMatrix2_injective : Function.Injective (shiftMatrix2 k) :=
  shiftAutPicard_injective.comp (integerProductMap_injective _ (truncatedAut2 k).injective)

theorem shiftMatrix1_apply (z : Multiplicative ℤ) (g : G1 k) :
    shiftMatrix1 k (z,g) = shiftPicard z * matrixTwist1 k g := rfl

theorem shiftMatrix2_apply (z : Multiplicative ℤ) (g : G2 k) :
    shiftMatrix2 k (z,g) = shiftPicard z * matrixTwist2 k g := rfl

def endShiftMatrix1 : (Multiplicative ℤ × G1 k) →* DPic (endDG1 k) :=
  (endDPicModel1 k).symm.toMonoidHom.comp (shiftMatrix1 k)

def endShiftMatrix2 : (Multiplicative ℤ × G2 k) →* DPic (endDG2 k) :=
  (endDPicModel2 k).symm.toMonoidHom.comp (shiftMatrix2 k)

theorem endShiftMatrix1_injective : Function.Injective (endShiftMatrix1 k) :=
  (endDPicModel1 k).symm.injective.comp (shiftMatrix1_injective k)

theorem endShiftMatrix2_injective : Function.Injective (endShiftMatrix2 k) :=
  (endDPicModel2 k).symm.injective.comp (shiftMatrix2_injective k)

theorem endShiftMatrix1_model (p : Multiplicative ℤ × G1 k) :
    endDPicModel1 k (endShiftMatrix1 k p) = shiftMatrix1 k p :=
  (endDPicModel1 k).apply_symm_apply _

theorem endShiftMatrix2_model (p : Multiplicative ℤ × G2 k) :
    endDPicModel2 k (endShiftMatrix2 k p) = shiftMatrix2 k p :=
  (endDPicModel2 k).apply_symm_apply _

end
end MaoLuShiftTwists
