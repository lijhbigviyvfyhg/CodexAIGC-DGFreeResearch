import MaoLuShiftTwists.DerivedCommutation

namespace MaoLuShiftTwists
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual
open MaoLuBimod MaoLuDerivedTensor MaoLuQuasiIsoPicard MaoLuDPicTwists MaoLuCentralBimod
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

def shiftAutPicard : (Multiplicative ℤ × (S ≃ₐ[k] S)) →* DPic (constantAlgebra (R := k) S) where
  toFun p := shiftPicard p.1 * algebraAutPicard k S p.2
  map_one' := by simp
  map_mul' p q := by
    let f := shiftPicard (k := k) (S := S)
    let g := algebraAutPicard k S
    change f (p.1*q.1) * g (p.2*q.2) = (f p.1*g p.2)*(f q.1*g q.2)
    rw [f.map_mul,g.map_mul]
    calc
      _ = f p.1 * (f q.1 * g p.2) * g q.2 := by simp only [mul_assoc]
      _ = f p.1 * (g p.2 * f q.1) * g q.2 :=
        congrArg (fun t => f p.1*t*g q.2) (shiftPicard_commute q.1 p.2).eq
      _ = _ := by simp only [mul_assoc]

theorem shiftAutPicard_apply (z : Multiplicative ℤ) (σ : S ≃ₐ[k] S) :
    shiftAutPicard (k := k) (S := S) (z,σ) = shiftPicard z * algebraAutPicard k S σ := rfl

def derivedRightShiftProductIso (σ : S ≃ₐ[k] S) (n : ℤ) :
    (toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)).obj (centralShift n) ⊗
        (toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)).obj
          (graph (constantAlgebraIso σ).hom) ≅
      (toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)).obj (rightTwistedShift σ n) :=
  derivedTensorOfLeftFlatIso _ (centralShift n) (graph (constantAlgebraIso σ).hom) (graph_left_kFlat _) ≪≫
    (toDerivedBimodule _ _).mapIso (rightShiftProductIso σ n)

theorem shiftAutPicard_class (n : ℤ) (σ : S ≃ₐ[k] S) :
    (shiftAutPicard (k := k) (S := S) (Multiplicative.ofAdd n,σ)).val =
      toSkeleton ((toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)).obj
        (rightTwistedShift σ n)) :=
  (congrArg₂ (fun x y => x*y) (shiftPicard_class n) (algebraAutPicard_class σ)).trans
    ((Skeleton.toSkeleton_tensorObj _ _).symm.trans (congr_toSkeleton_of_iso (derivedRightShiftProductIso σ n)))

end
end MaoLuShiftTwists
