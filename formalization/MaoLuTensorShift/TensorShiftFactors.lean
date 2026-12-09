import MaoLuTensorShift.TensorScalarFirst
import MaoLuTensorShift.RelativeRegularNatural
import MaoLuTensorShift.UnderlyingTensorNatural

namespace MaoLuTensorShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual
open MaoLuConstantModules MaoLuCentralBimod MaoLuBimod MaoLuDerivedTensor
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def tensorShiftBaseIso (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (n : ℤ) :
    (centralTensor P (centralShift (R := R) (S := S) n)).X≅
      relativeTensor (forgetLeftActionObj P) (shiftModule (regularModule (constantAlgebra S)) n) :=
  underlyingTensorIso P (centralShift n) ≪≫
    (relativeTensorCovariant (forgetLeftActionObj P)).mapIso (centralLeftIso (shiftedRegular n))

def tensorShiftTranslationIso (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (n : ℤ) :=
  (relativeTensorDGFunctor (forgetLeftActionObj P)).shiftIso (regularModule (constantAlgebra S)) n

def tensorShiftRegularIso (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (n : ℤ) :=
  (shiftFunctor (Complex R) n).mapIso (relativeTensorRegularIso (forgetLeftActionObj P))

theorem tensorShiftBase_scalar (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (n : ℤ) (s : S) :
    (scalarEnd ((forgetRightAction (constantAlgebra S) (constantAlgebra S)).obj
      (centralTensor P (centralShift (R := R) (S := S) n))) s).hom≫(tensorShiftBaseIso P n).hom=
      (tensorShiftBaseIso P n).hom≫relativeTensorMap (leftScalarRightEnd P s)
        (𝟙 (shiftModule (regularModule (constantAlgebra S)) n)) := by
  let U := centralShift (R := R) (S := S) n
  let f := leftScalarRightEnd P s
  let w := (underlyingTensorIso P U).hom
  let c := (relativeTensorCovariant (forgetLeftActionObj P)).map (centralLeftIso (shiftedRegular n)).hom
  have h₁ : (scalarEnd ((forgetRightAction (constantAlgebra S) (constantAlgebra S)).obj (centralTensor P U)) s).hom≫w=
      w≫relativeTensorMap f (𝟙 ((forgetRightAction _ _).obj U)) := by
    refine (congrArg (fun z => z≫w) (tensor_leftScalarEnd P U s)).trans ?_
    simpa only [CategoryTheory.Functor.map_id] using underlyingTensorIso_naturality (leftScalarEnd P s) (𝟙 U)
  have h₂ : relativeTensorMap f (𝟙 ((forgetRightAction _ _).obj U))≫c=
      c≫relativeTensorMap f (𝟙 (shiftedRegular (R := R) (S := S) n)) :=
    relativeTensorMap_square f (centralLeftIso (shiftedRegular n)).hom
  exact intertwining_comp_two (C := Complex R) _ _ _ w c h₁ h₂

theorem tensorShiftTranslation_scalar (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (n : ℤ) (s : S) :
    relativeTensorMap (leftScalarRightEnd P s) (𝟙 (shiftModule (regularModule (constantAlgebra S)) n))≫
      (tensorShiftTranslationIso P n).hom=(tensorShiftTranslationIso P n).hom≫
        (shiftFunctor (Complex R) n).map (relativeTensorMap (leftScalarRightEnd P s) (𝟙 (regularModule (constantAlgebra S)))) :=
  relativeTensorShiftHom_naturality_right (leftScalarRightEnd P s) (regularModule (constantAlgebra S)) n

theorem tensorShiftRegular_scalar (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (n : ℤ) (s : S) :
    (shiftFunctor (Complex R) n).map (relativeTensorMap (leftScalarRightEnd P s) (𝟙 (regularModule (constantAlgebra S))))≫
      (tensorShiftRegularIso P n).hom=(tensorShiftRegularIso P n).hom≫
        (shiftFunctor (Complex R) n).map (leftScalarRightEnd P s).hom := by
  let G := shiftFunctor (Complex R) n
  exact (G.map_comp _ _).symm.trans
    ((congrArg G.map (relativeTensorRegularIso_naturality (leftScalarRightEnd P s))).trans (G.map_comp _ _))

theorem tensorShiftTarget_scalar (P : Bimod (constantAlgebra (R := R) S) (constantAlgebra S)) (n : ℤ) (s : S) :
    (shiftFunctor (Complex R) n).map (leftScalarRightEnd P s).hom=
      (scalarEnd (shiftModule ((forgetRightAction (constantAlgebra S) (constantAlgebra S)).obj P) n) s).hom := by
  let G := shiftFunctor (Complex R) n
  let L := (forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra S)).obj P
  exact (congrArg G.map (leftScalarRightEnd_hom P s)).trans
    (((congrArg (fun f => f.hom) (scalarEnd_shift L s n)).trans (moduleShiftFunctor_map_hom _ n)).symm)

end
end MaoLuTensorShift
