import MaoLuTensorShift.RelativeShiftNatural

namespace MaoLuTensorShift
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual
open MaoLuConstantModules MaoLuCentralBimod MaoLuBimod MaoLuDerivedTensor
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def leftScalarEnd (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S) : P⟶P where
  hom := (scalarEnd ((forgetRightAction _ _).obj P) s).hom
  left_act_hom := by
    let L : LeftModule (constantAlgebra (R := R) S) := (forgetRightAction _ _).obj P
    letI := L.mod
    let f : L⟶L := scalarEnd L s
    exact IsMod_Hom.smul_hom (A := (constantAlgebra (R := R) S).X) (f := f.hom)
  right_act_hom := by
    apply tensor_hom_ext
    intro i j q hij m a
    simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,tmul_whiskerRight]
    change (scalarEnd ((forgetRightAction _ _).obj P) s).hom.f q (rightElem P i j q hij m a)=
      rightElem P i j q hij ((scalarEnd ((forgetRightAction _ _).obj P) s).hom.f i m) a
    rw [scalarEnd_component,scalarEnd_component]
    change leftElem P 0 q q (zero_add q) (scalarElement s) (rightElem P i j q hij m a)=
      rightElem P i j q hij (leftElem P 0 i i (zero_add i) (scalarElement s) m) a
    exact (middleElem_assoc' P 0 i j i q q (zero_add i) hij (by omega) (scalarElement s) m a).symm

def leftScalarRightEnd (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S) :
    forgetLeftActionObj P⟶forgetLeftActionObj P := (forgetLeftAction _ _).map (leftScalarEnd P s)

theorem leftScalarRightEnd_hom (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (s : S) :
    (leftScalarRightEnd P s).hom=(scalarEnd ((forgetRightAction _ _).obj P) s).hom := rfl

end
end MaoLuTensorShift
