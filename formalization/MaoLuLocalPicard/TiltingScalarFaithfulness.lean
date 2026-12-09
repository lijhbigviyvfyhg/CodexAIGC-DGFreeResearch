import MaoLuLocalPicard.TensorAnnihilators
import MaoLuShiftTwists.TensorFlatModel

namespace MaoLuLocalPicard
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuRightActions MaoLuCentralBimod MaoLuTwistFaithful MaoLuQuasiIsoPicard MaoLuDerivedTensor
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

/-- Actual tensor-inverse data forces faithfulness of the right scalar action.
Only the actual left K-flatness needed for the tensor comparison is required. -/
theorem tilting_leftFlat_right_scalar_faithful
    (P : Bimod (constantAlgebra (R := k) S) (constantAlgebra S))
    (hflat : IsKFlat ((forgetRightAction _ _).obj P))
    (hP : IsTwoSidedTilting (constantAlgebra S) ((toDerivedBimodule _ _).obj P)) (s : S)
    (hs : (rightElementAction _ _ (constantElement (R := k) s)).app P=0) : s=0 := by
  let A := constantAlgebra (R := k) S
  let L := toDerivedBimodule A A
  obtain ⟨Z,_,⟨ei⟩⟩ := hP
  letI : L.EssSurj := Localization.essSurj L (bimoduleQuasiIsomorphisms A A)
  let M := L.objPreimage Z
  let eM := L.objObjPreimageIso Z
  let e : L.obj (M.tensorBimod P)≅L.obj (Bimod.regular A) :=
    (MaoLuShiftTwists.derivedTensorOfLeftFlatIso A M P hflat).symm≪≫
      tensorIso eM (Iso.refl (L.obj P))≪≫ei≪≫derivedTensorUnitIso A
  exact right_scalar_zero_of_derived_regular_iso (M.tensorBimod P) s e (tensor_right_element_zero M P s hs)

end
end MaoLuLocalPicard
