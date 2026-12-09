import MaoLuShiftTwists.ShiftedGraphIso

namespace MaoLuShiftTwists
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual
open MaoLuBimod MaoLuDerivedTensor MaoLuQuasiIsoPicard MaoLuDPicTwists MaoLuCentralBimod
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

def derivedShiftTwistCommuteIso (σ : S ≃ₐ[k] S) (n : ℤ) :
    (toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)).obj (centralShift n) ⊗
        (toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)).obj
          (graph (constantAlgebraIso σ).hom) ≅
      (toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)).obj
          (graph (constantAlgebraIso σ).hom) ⊗
        (toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)).obj (centralShift n) :=
  derivedTensorOfLeftFlatIso _ (centralShift n) (graph (constantAlgebraIso σ).hom) (graph_left_kFlat _) ≪≫
    (toDerivedBimodule _ _).mapIso (shiftTwistCommuteIso σ n) ≪≫
      (derivedTensorOfLeftFlatIso _ (graph (constantAlgebraIso σ).hom) (centralShift n) (centralShift_kFlat n).1).symm

theorem algebraAutPicard_class (σ : S ≃ₐ[k] S) :
    (algebraAutPicard k S σ).val = toSkeleton
      ((toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)).obj
        (graph (constantAlgebraIso σ).hom)) :=
  dgAutPicard_class (constantAlgebra (R := k) S) (constantAlgebraIso σ)

theorem shiftPicard_commute (z : Multiplicative ℤ) (σ : S ≃ₐ[k] S) :
    Commute (shiftPicard (k := k) (S := S) z) (algebraAutPicard k S σ) := by
  change shiftPicard (k := k) (S := S) z * algebraAutPicard k S σ =
    algebraAutPicard k S σ * shiftPicard (k := k) (S := S) z
  apply Units.ext
  let Q := toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)
  let U := (shiftPicard (k := k) (S := S) z).val
  let V := (algebraAutPicard k S σ).val
  have hU : U = toSkeleton (Q.obj (centralShift z.toAdd)) := shiftPicard_class z.toAdd
  have hV : V = toSkeleton (Q.obj (graph (constantAlgebraIso σ).hom)) := algebraAutPicard_class σ
  change U * V = V * U
  exact (congrArg₂ (fun x y => x*y) hU hV).trans
    ((Skeleton.toSkeleton_tensorObj _ _).symm.trans
      ((congr_toSkeleton_of_iso (derivedShiftTwistCommuteIso σ z.toAdd)).trans
        ((Skeleton.toSkeleton_tensorObj _ _).trans (congrArg₂ (fun x y => x*y) hV hU).symm)))

end
end MaoLuShiftTwists
