import MaoLuTensorAction.TensorFamily
import MaoLuTensorAction.FlatInputs

namespace MaoLuTensorAction
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDerivedPairs MaoLuTiltingAction
noncomputable section
universe u
variable {k : Type u} [Field k] {A B : DGAlgebra.Algebra k}

def flatModuleForget (B : DGAlgebra.Algebra k) : FlatBimodule (B,baseAlgebra k) ⥤ LeftModule B :=
  (flatBimodProperty (B,baseAlgebra k)).ι ⋙ forgetRightAction B (baseAlgebra k)

def flatModuleHomotopyInput (B : DGAlgebra.Algebra k) :
    FlatBimodule (B,baseAlgebra k) ⥤ ModuleHomotopyCategory B :=
  flatModuleForget B ⋙ toModuleHomotopy B

def flatTensorCounitIso (P : Bimod A B) :
    flatModuleHomotopyInput B ⋙ (homotopyToDerived B ⋙ derivedBimoduleTensor P) ≅
      flatModuleHomotopyInput B ⋙ (bimoduleTensorHomotopy P ⋙ homotopyToDerived A) := by
  let τ := Functor.whiskerLeft (flatModuleHomotopyInput B) (derivedBimoduleTensorCounit P)
  letI (N : FlatBimodule (B,baseAlgebra k)) : IsIso (τ.app N) :=
    derivedBimoduleTensorCounit_isIso_of_flat P _ N.property.1
  letI : IsIso τ := NatIso.isIso_of_isIso_app τ
  exact asIso τ

def moduleTensorFunctorPreIso (P : Bimod A B) :
    toDerived B ⋙ moduleTensorFunctor P ≅
      strictToHomotopyDerived B ⋙ (derivedBimoduleTensor P ⋙ (derivedEquivalence A).inverse) :=
  (Functor.associator (toDerived B)
    ((derivedEquivalence B).functor ⋙ derivedBimoduleTensor P) (derivedEquivalence A).inverse).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator (toDerived B)
      (derivedEquivalence B).functor (derivedBimoduleTensor P)).symm (derivedEquivalence A).inverse ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (derivedEquivalenceFunctorFactors B) (derivedBimoduleTensor P))
      (derivedEquivalence A).inverse ≪≫
    Functor.associator _ _ _

def homotopyTensorStrictPreIso (P : Bimod A B) :
    toModuleHomotopy B ⋙ (bimoduleTensorHomotopy P ⋙ homotopyToDerived A) ≅
      bimoduleTensorModuleFunctor P ⋙ strictToHomotopyDerived A :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (bimoduleTensorHomotopyFactors P) (homotopyToDerived A) ≪≫
    Functor.associator _ _ _

/-- The derived functor is computed by the strict tensor on the actual flat
input subcategory; the counit and localization comparisons are natural. -/
def moduleTensorFlatStrictIso (P : Bimod A B) :
    (flatModuleForget B ⋙ toDerived B) ⋙ moduleTensorFunctor P ≅
      (flatModuleForget B ⋙ bimoduleTensorModuleFunctor P) ⋙ toDerived A := by
  let U := flatModuleForget B
  let S := toModuleHomotopy B
  let Q := homotopyToDerived B
  let T := derivedBimoduleTensor P
  let H := bimoduleTensorHomotopy P
  let Q' := homotopyToDerived A
  let I := (derivedEquivalence A).inverse
  let V := bimoduleTensorModuleFunctor P
  exact Functor.associator U (toDerived B) (moduleTensorFunctor P) ≪≫
    Functor.isoWhiskerLeft U (moduleTensorFunctorPreIso P) ≪≫
    Functor.isoWhiskerLeft U (Functor.associator S Q (T ⋙ I)) ≪≫
    Functor.isoWhiskerLeft U (Functor.isoWhiskerLeft S (Functor.associator Q T I).symm) ≪≫
    (Functor.associator U S ((Q ⋙ T) ⋙ I)).symm ≪≫
    (Functor.associator (U ⋙ S) (Q ⋙ T) I).symm ≪≫
    Functor.isoWhiskerRight (flatTensorCounitIso P) I ≪≫
    Functor.isoWhiskerRight (Functor.associator U S (H ⋙ Q')) I ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft U (homotopyTensorStrictPreIso P)) I ≪≫
    Functor.isoWhiskerRight (Functor.associator U V (strictToHomotopyDerived A)).symm I ≪≫
    Functor.associator (U ⋙ V) (strictToHomotopyDerived A) I ≪≫
    Functor.isoWhiskerLeft (U ⋙ V) (derivedEquivalenceInverseFactors A)

def tensorBaseBimoduleComparison (P : Bimod A B) :
    forgetRightAction B (baseAlgebra k) ⋙ bimoduleTensorModuleFunctor P ≅
      InternalBimodule.tensorLeft P ⋙ forgetRightAction A (baseAlgebra k) := by
  let E := baseBimoduleEquivalence B
  let H := baseBimoduleEquivalence A
  let T := InternalBimodule.tensorLeft (D := baseAlgebra k) P
  change E.inverse ⋙ (E.functor ⋙ (T ⋙ H.inverse)) ≅ T ⋙ H.inverse
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight E.counitIso _ ≪≫ Functor.leftUnitor _

def moduleTensorFunctorFlatInputIso (P : Bimod A B) :
    flatModuleInput B ⋙ moduleTensorFunctor P ≅ strictTensorIntoModules P := by
  let U := (flatBimodProperty (B,baseAlgebra k)).ι
  let V := forgetRightAction B (baseAlgebra k)
  let T := bimoduleTensorModuleFunctor P
  let K := InternalBimodule.tensorLeft (D := baseAlgebra k) P
  let V' := forgetRightAction A (baseAlgebra k)
  exact Functor.isoWhiskerRight (Functor.associator U V (toDerived B)).symm _ ≪≫
    moduleTensorFlatStrictIso P ≪≫
    Functor.isoWhiskerRight (Functor.associator U V T) (toDerived A) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft U (tensorBaseBimoduleComparison P)) (toDerived A) ≪≫
    Functor.isoWhiskerRight (Functor.associator U K V').symm (toDerived A) ≪≫
    Functor.associator (U ⋙ K) V' (toDerived A)

end
end MaoLuTensorAction
