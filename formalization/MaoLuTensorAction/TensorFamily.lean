import MaoLuDerivedObstruction
import MaoLuTensorAction.Support.BimoduleTensorDGNaturality

namespace MaoLuTensorAction
open CategoryTheory DGAlgebra HomologicalComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- The actual derived tensor with a strict bimodule, transported between the
two already proved localization models. Its input is resolved projectively. -/
def moduleTensorFunctor (P : Bimod B A) : Derived A ⥤ Derived B :=
  ((derivedEquivalence A).functor ⋙ derivedBimoduleTensor P) ⋙ (derivedEquivalence B).inverse

instance moduleTensorFunctor_additive (P : Bimod B A) : (moduleTensorFunctor P).Additive := by
  unfold moduleTensorFunctor
  infer_instance

instance moduleTensorFunctor_linear (P : Bimod B A) : (moduleTensorFunctor P).Linear R := by
  unfold moduleTensorFunctor
  infer_instance

instance moduleTensorFunctor_commShift (P : Bimod B A) : (moduleTensorFunctor P).CommShift ℤ := by
  unfold moduleTensorFunctor
  infer_instance

instance moduleTensorFunctor_triangulated (P : Bimod B A) : (moduleTensorFunctor P).IsTriangulated := by
  unfold moduleTensorFunctor
  infer_instance

def moduleTensorStrictFamily (B A : DGAlgebra.Algebra R) : Bimod B A ⥤ (Derived A ⥤ Derived B) :=
  derivedBimoduleTensorBifunctor B A ⋙
    (Functor.whiskeringLeft (Derived A) (HomotopyDerived A) (HomotopyDerived B)).obj (derivedEquivalence A).functor ⋙
    (Functor.whiskeringRight (Derived A) (HomotopyDerived B) (Derived B)).obj (derivedEquivalence B).inverse

theorem moduleTensorStrictFamily_obj (B A : DGAlgebra.Algebra R) (P : Bimod B A) :
    (moduleTensorStrictFamily B A).obj P = moduleTensorFunctor P := rfl

theorem moduleTensorStrictFamily_inverts (B A : DGAlgebra.Algebra R) :
    (MaoLuBimod.bimoduleQuasiIsomorphisms B A).IsInvertedBy (moduleTensorStrictFamily B A) := by
  intro P Q f hf
  letI : IsIso (derivedBimoduleTensorNatTrans f) := derivedBimoduleTensorNatTrans_isIso f hf
  change IsIso (Functor.whiskerRight
    (Functor.whiskerLeft (derivedEquivalence A).functor (derivedBimoduleTensorNatTrans f))
      (derivedEquivalence B).inverse)
  infer_instance

/-- A functor on the actual localization of bimodules at quasi-isomorphisms. -/
def kernelTensorFamily (B A : DGAlgebra.Algebra R) :
    MaoLuBimod.DerivedBimodule B A ⥤ (Derived A ⥤ Derived B) :=
  Localization.lift (moduleTensorStrictFamily B A) (moduleTensorStrictFamily_inverts B A)
    (MaoLuBimod.toDerivedBimodule B A)

def kernelTensorFamilyFactors (B A : DGAlgebra.Algebra R) :
    MaoLuBimod.toDerivedBimodule B A ⋙ kernelTensorFamily B A ≅ moduleTensorStrictFamily B A :=
  Localization.fac (moduleTensorStrictFamily B A) (moduleTensorStrictFamily_inverts B A)
    (MaoLuBimod.toDerivedBimodule B A)

def kernelTensorRepresentative (P : MaoLuBimod.DerivedBimodule B A) : Bimod B A := by
  let L := MaoLuBimod.toDerivedBimodule B A
  letI : L.EssSurj := Localization.essSurj L (MaoLuBimod.bimoduleQuasiIsomorphisms B A)
  exact L.objPreimage P

def kernelTensorRepresentativeIso (P : MaoLuBimod.DerivedBimodule B A) :
    (MaoLuBimod.toDerivedBimodule B A).obj (kernelTensorRepresentative P) ≅ P := by
  let L := MaoLuBimod.toDerivedBimodule B A
  letI : L.EssSurj := Localization.essSurj L (MaoLuBimod.bimoduleQuasiIsomorphisms B A)
  exact L.objObjPreimageIso P

def kernelTensorModelIso (P : MaoLuBimod.DerivedBimodule B A) :
    (kernelTensorFamily B A).obj P ≅ moduleTensorFunctor (kernelTensorRepresentative P) :=
  ((kernelTensorFamily B A).mapIso (kernelTensorRepresentativeIso P)).symm ≪≫
    (kernelTensorFamilyFactors B A).app (kernelTensorRepresentative P)

instance kernelTensor_additive (P : MaoLuBimod.DerivedBimodule B A) :
    ((kernelTensorFamily B A).obj P).Additive :=
  Functor.additive_of_iso (F := moduleTensorFunctor (kernelTensorRepresentative P))
    (kernelTensorModelIso P).symm

instance kernelTensor_linear (P : MaoLuBimod.DerivedBimodule B A) :
    ((kernelTensorFamily B A).obj P).Linear R :=
  Functor.linear_of_iso (R := R) (F := moduleTensorFunctor (kernelTensorRepresentative P))
    (kernelTensorModelIso P).symm

instance kernelTensor_commShift (P : MaoLuBimod.DerivedBimodule B A) :
    ((kernelTensorFamily B A).obj P).CommShift ℤ :=
  Functor.CommShift.ofIso (kernelTensorModelIso P).symm ℤ

instance kernelTensorModelIso_inv_commShift (P : MaoLuBimod.DerivedBimodule B A) :
    NatTrans.CommShift (kernelTensorModelIso P).symm.hom ℤ :=
  Functor.CommShift.ofIso_compatibility (kernelTensorModelIso P).symm ℤ

instance kernelTensor_triangulated (P : MaoLuBimod.DerivedBimodule B A) :
    ((kernelTensorFamily B A).obj P).IsTriangulated :=
  Functor.isTriangulated_of_iso (kernelTensorModelIso P).symm

end
end MaoLuTensorAction
