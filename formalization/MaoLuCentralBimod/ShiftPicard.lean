import MaoLuCentralBimod.ShiftTensorActions

namespace MaoLuCentralBimod
open CategoryTheory MonoidalCategory DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuBimod MaoLuDerivedTensor MaoLuQuasiIsoPicard
noncomputable section

theorem truncated_nontrivial (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) (hn : 0 < n) :
    Nontrivial (Truncated R n) := by
  let i : Fin n := ⟨0,hn⟩
  apply nontrivial_of_ne (truncatedBasis R n i) 0
  intro h
  have he := congrArg (fun x => (truncatedBasis R n).repr x i) h
  simpa using he

instance truncated3Nontrivial (R : Type) [CommRing R] [Nontrivial R] : Nontrivial (Truncated R 3) :=
  truncated_nontrivial R 3 (by decide)

instance truncated4Nontrivial (R : Type) [CommRing R] [Nontrivial R] : Nontrivial (Truncated R 4) :=
  truncated_nontrivial R 4 (by decide)

variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

def derivedShiftTensorIso (n m : ℤ) :
    (toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)).obj (centralShift n) ⊗
      (toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)).obj (centralShift m) ≅
        (toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)).obj (centralShift (n+m)) :=
  derivedTensorFlatModelIso (constantAlgebra (R := k) S)
    ⟨centralShift n,centralShift_kFlat n⟩ ⟨centralShift m,centralShift_kFlat m⟩ ≪≫
      (toDerivedBimodule _ _).mapIso (shiftTensorIso n m)

theorem centralShiftClass_mul (n m : ℤ) :
    centralShiftClass (R := k) (S := S) n * centralShiftClass (R := k) (S := S) m =
      centralShiftClass (R := k) (S := S) (n+m) :=
  (Skeleton.toSkeleton_tensorObj _ _).symm.trans (congr_toSkeleton_of_iso (derivedShiftTensorIso n m))

theorem centralShiftClass_zero : centralShiftClass (R := k) (S := S) 0 = 1 := by
  rw [Skeleton.one_eq]
  exact congr_toSkeleton_of_iso ((toDerivedBimodule _ _).mapIso centralShiftZeroIso ≪≫
    (derivedTensorUnitIso (constantAlgebra (R := k) S)).symm)

def shiftUnit (n : ℤ) : DPic (constantAlgebra (R := k) S) where
  val := centralShiftClass n
  inv := centralShiftClass (-n)
  val_inv := (centralShiftClass_mul n (-n)).trans
    ((congrArg (centralShiftClass (R := k) (S := S)) (add_neg_cancel n)).trans centralShiftClass_zero)
  inv_val := (centralShiftClass_mul (-n) n).trans
    ((congrArg (centralShiftClass (R := k) (S := S)) (neg_add_cancel n)).trans centralShiftClass_zero)

theorem shiftUnit_val (n : ℤ) :
    (shiftUnit (k := k) (S := S) n).val = centralShiftClass (R := k) (S := S) n := rfl

def shiftPicard : Multiplicative ℤ →* DPic (constantAlgebra (R := k) S) where
  toFun z := shiftUnit z.toAdd
  map_one' := Units.ext centralShiftClass_zero
  map_mul' z w := Units.ext (centralShiftClass_mul z.toAdd w.toAdd).symm

theorem shiftPicard_class (n : ℤ) :
    (shiftPicard (k := k) (S := S) (Multiplicative.ofAdd n)).val =
      toSkeleton ((toDerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)).obj
        (centralShift n)) := rfl

theorem shiftPicard_injective [Nontrivial S] :
    Function.Injective (shiftPicard (k := k) (S := S)) := by
  intro n m h
  have he := centralShiftClass_injective (R := k) (S := S) (congrArg Units.val h)
  exact Multiplicative.ext he

def endShiftPicard1 (k : Type) [Field k] : Multiplicative ℤ →* DPic (endDG1 k) :=
  (endDPicModel1 k).symm.toMonoidHom.comp (shiftPicard (k := k) (S := Truncated k 3))

def endShiftPicard2 (k : Type) [Field k] : Multiplicative ℤ →* DPic (endDG2 k) :=
  (endDPicModel2 k).symm.toMonoidHom.comp (shiftPicard (k := k) (S := Truncated k 4))

theorem endShiftPicard1_injective (k : Type) [Field k] : Function.Injective (endShiftPicard1 k) :=
  (endDPicModel1 k).symm.injective.comp shiftPicard_injective

theorem endShiftPicard2_injective (k : Type) [Field k] : Function.Injective (endShiftPicard2 k) :=
  (endDPicModel2 k).symm.injective.comp shiftPicard_injective

end
end MaoLuCentralBimod
