import MaoLuDerivedObstruction

namespace MaoLuTensorAction
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDerivedPairs MaoLuCoherence MaoLuTiltingAction
noncomputable section
universe u
variable {k : Type u} [Field k]

def flatModuleInput (A : DGAlgebra.Algebra k) : FlatBimodule (A,baseAlgebra k) ⥤ Derived A :=
  (flatBimodProperty (A,baseAlgebra k)).ι ⋙ (forgetRightAction A (baseAlgebra k) ⋙ toDerived A)

def flatModelModuleFactors (A : DGAlgebra.Algebra k) :
    toFlatDerived (A,baseAlgebra k) ⋙ (flatModelModuleEquivalence A).functor ≅ flatModuleInput A := by
  let p := (A,baseAlgebra k)
  let U := (flatBimodProperty p).ι
  let E := flatBimoduleDerivedEquivalence p
  let H := derivedBaseBimoduleEquivalence A
  change toFlatDerived p ⋙ (E.functor ⋙ H.functor) ≅
    U ⋙ (forgetRightAction A (baseAlgebra k) ⋙ toDerived A)
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (flatBimoduleDerivedFactors p) H.functor ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft U (derivedBaseBimoduleFactors A)

instance flatModuleInput_isLocalization (A : DGAlgebra.Algebra k) :
    (flatModuleInput A).IsLocalization (flatQuasiIsomorphisms (A,baseAlgebra k)) := by
  letI := MaoLuDerivedPairs.toFlatDerived_localization (A,baseAlgebra k)
  exact Functor.IsLocalization.of_equivalence_target (toFlatDerived (A,baseAlgebra k))
    (flatQuasiIsomorphisms (A,baseAlgebra k)) _ (flatModelModuleEquivalence A) (flatModelModuleFactors A)

def modelTensorFunctor {A B : DGAlgebra.Algebra k} (M : FlatDerivedBimodule (A,B)) :
    Derived B ⥤ Derived A :=
  (flatModelModuleEquivalence B).inverse ⋙
    ((explicitCurriedTensor A B (baseAlgebra k)).obj M ⋙ (flatModelModuleEquivalence A).functor)

def strictTensorIntoModules {A B : DGAlgebra.Algebra k} (P : Bimod A B) :
    FlatBimodule (B,baseAlgebra k) ⥤ Derived A :=
  ((flatBimodProperty (B,baseAlgebra k)).ι ⋙ InternalBimodule.tensorLeft P) ⋙
    (forgetRightAction A (baseAlgebra k) ⋙ toDerived A)

def flatTensorStrictUnderlyingIso {A B : DGAlgebra.Algebra k} (P : FlatBimodule (A,B)) :
    (flatCurried A B (baseAlgebra k)).obj P ⋙ (flatBimodProperty (A,baseAlgebra k)).ι ≅
      (flatBimodProperty (B,baseAlgebra k)).ι ⋙ InternalBimodule.tensorLeft P.obj :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro N N' f
    change MaoLuDerivedTensor.tensorMap (𝟙 P.obj) f ≫ 𝟙 _ =
      𝟙 _ ≫ Bimod.whiskerLeft P.obj f
    simp only [Category.comp_id, Category.id_comp, MaoLuDerivedTensor.tensorMap,
      Bimod.id_whiskerRight_bimod])

/-- The legacy flat model computes the genuine balanced tensor on flat inputs. -/
def strictModelTensorFlatInputIso {A B : DGAlgebra.Algebra k} (P : FlatBimodule (A,B)) :
    flatModuleInput B ⋙ modelTensorFunctor ((toFlatDerived (A,B)).obj P) ≅
      strictTensorIntoModules P.obj := by
  let Q := toFlatDerived (B,baseAlgebra k)
  let EB := flatModelModuleEquivalence B
  let EA := flatModelModuleEquivalence A
  let K := (explicitCurriedTensor A B (baseAlgebra k)).obj ((toFlatDerived (A,B)).obj P)
  let W := (flatCurried A B (baseAlgebra k)).obj P
  let U := (flatBimodProperty (A,baseAlgebra k)).ι
  let V := forgetRightAction A (baseAlgebra k) ⋙ toDerived A
  change flatModuleInput B ⋙ (EB.inverse ⋙ (K ⋙ EA.functor)) ≅ strictTensorIntoModules P.obj
  exact Functor.isoWhiskerRight (flatModelModuleFactors B).symm _ ≪≫
    Functor.associator Q EB.functor _ ≪≫
    Functor.isoWhiskerLeft Q
      ((Functor.associator EB.functor EB.inverse (K ⋙ EA.functor)).symm ≪≫
        Functor.isoWhiskerRight EB.unitIso.symm (K ⋙ EA.functor) ≪≫ Functor.leftUnitor _) ≪≫
    (Functor.associator Q K EA.functor).symm ≪≫
    Functor.isoWhiskerRight ((explicitCurriedTensorFactors A B (baseAlgebra k)).app P) EA.functor ≪≫
    Functor.associator W (toFlatDerived (A,baseAlgebra k)) EA.functor ≪≫
    Functor.isoWhiskerLeft W (flatModelModuleFactors A) ≪≫
    (Functor.associator W U V).symm ≪≫
    Functor.isoWhiskerRight (flatTensorStrictUnderlyingIso P) V

end
end MaoLuTensorAction
