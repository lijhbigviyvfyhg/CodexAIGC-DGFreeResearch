import MaoLuResidueParameters
import MaoLuBimoduleBidual.Support.ModuleRestrictionProjective
import MaoLuBimoduleBidual.Support.InternalTensorRegularRestriction
import MaoLuBimoduleBidual.Support.BimoduleEnveloping

namespace MaoLuBimoduleBidual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuTiltingAction
noncomputable section
variable {k : Type} [Field k] {A C : DGAlgebra.Algebra k}

/-- Over a field, the actual restricted tensor regular module is free on a
field complex and hence K-projective. No algebra resolution is assumed. -/
theorem field_tensorRestriction_projective (A C : DGAlgebra.Algebra k)
    (P : LeftModule (A ⊗ C)) (hP : IsKProjective P) :
    IsKProjective ((restrictScalars (InternalModule.tensorMonoidLeft A C)).obj P) := by
  apply isKProjective_restrictScalars_of_regularKProjective _ ?_ P hP
  exact MaoLuDerivedTensor.isKProjective_of_moduleIso (tensorRegularRestrictLeftIso A C).symm
    (MaoLuDerivedTensor.field_freeModule_projective A C.X)

def projectiveEnvelopeModule (P : Bimod A C) : LeftModule (envelopingAlgebra A C) :=
  ((projectiveDerivedSection (envelopingAlgebra A C)).obj
    ((strictToHomotopyDerived (envelopingAlgebra A C)).obj
      ((bimoduleEnvelopingEquivalence A C).functor.obj P))).as

theorem projectiveEnvelopeModule_projective (P : Bimod A C) :
    IsKProjective (projectiveEnvelopeModule P) :=
  (isKProjective_iff _).2 (projectiveDerivedSection_projective (envelopingAlgebra A C) _)

def projectiveEnvelopeModuleMap (P : Bimod A C) :
    projectiveEnvelopeModule P ⟶ (bimoduleEnvelopingEquivalence A C).functor.obj P :=
  MaoLuScalar.homotopyRep ((projectiveDerivedSectionAdjunction (envelopingAlgebra A C)).counit.app
    ((toModuleHomotopy (envelopingAlgebra A C)).obj
      ((bimoduleEnvelopingEquivalence A C).functor.obj P)))

theorem projectiveEnvelopeModuleMap_quasiIso (P : Bimod A C) :
    IsQuasiIso (projectiveEnvelopeModuleMap P) := by
  apply (toModuleHomotopy_mem_quasiIso_iff _ _).1
  rw [projectiveEnvelopeModuleMap,MaoLuScalar.homotopyRep_spec]
  exact projectiveDerivedSectionCounit_quasiIso _ _

def leftProjectiveBimoduleModel (P : Bimod A C) : Bimod A C :=
  (bimoduleEnvelopingEquivalence A C).inverse.obj (projectiveEnvelopeModule P)

def leftProjectiveBimoduleModelMap (P : Bimod A C) : leftProjectiveBimoduleModel P ⟶ P :=
  (bimoduleEnvelopingEquivalence A C).inverse.map (projectiveEnvelopeModuleMap P) ≫
    (bimoduleEnvelopingEquivalence A C).unitIso.inv.app P

theorem leftProjectiveBimoduleModelMap_hom (P : Bimod A C) :
    (leftProjectiveBimoduleModelMap P).hom = (projectiveEnvelopeModuleMap P).hom := by
  change (projectiveEnvelopeModuleMap P).hom ≫ 𝟙 _ = _
  exact Category.comp_id _

theorem leftProjectiveBimoduleModelMap_quasiIso (P : Bimod A C) :
    bimoduleQuasiIsomorphisms A C (leftProjectiveBimoduleModelMap P) := by
  change QuasiIso (leftProjectiveBimoduleModelMap P).hom
  rw [leftProjectiveBimoduleModelMap_hom]
  exact projectiveEnvelopeModuleMap_quasiIso P

theorem leftProjectiveBimoduleModel_projective (P : Bimod A C) :
    IsKProjective (InternalBimodule.toLeftModule (leftProjectiveBimoduleModel P)) :=
  field_tensorRestriction_projective A (oppositeAlgebra C) (projectiveEnvelopeModule P)
    (projectiveEnvelopeModule_projective P)

def leftProjectiveBimoduleModelDerivedIso (P : Bimod A C) :
    (toDerivedBimodule A C).obj (leftProjectiveBimoduleModel P) ≅ (toDerivedBimodule A C).obj P := by
  letI : IsIso ((toDerivedBimodule A C).map (leftProjectiveBimoduleModelMap P)) :=
    Localization.inverts (toDerivedBimodule A C) (bimoduleQuasiIsomorphisms A C)
      (leftProjectiveBimoduleModelMap P) (leftProjectiveBimoduleModelMap_quasiIso P)
  exact asIso ((toDerivedBimodule A C).map (leftProjectiveBimoduleModelMap P))

def dpicRawRepresentative (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A) : Bimod A A := by
  let L := toDerivedBimodule A A
  letI : L.EssSurj := Localization.essSurj L (bimoduleQuasiIsomorphisms A A)
  exact L.objPreimage x.val.out

def dpicRawRepresentativeIso (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A) :
    (toDerivedBimodule A A).obj (dpicRawRepresentative A x) ≅ x.val.out := by
  let L := toDerivedBimodule A A
  letI : L.EssSurj := Localization.essSurj L (bimoduleQuasiIsomorphisms A A)
  exact L.objObjPreimageIso x.val.out

theorem dpicRawRepresentative_class (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A) :
    toSkeleton ((toDerivedBimodule A A).obj (dpicRawRepresentative A x)) = x.val :=
  (toSkeleton_eq_toSkeleton_iff.mpr ⟨dpicRawRepresentativeIso A x⟩).trans (Quotient.out_eq x.val)

def dpicResolvingRepresentative (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A) : Bimod A A :=
  leftProjectiveBimoduleModel (dpicRawRepresentative A x)

theorem dpicResolvingRepresentative_class (A : DGAlgebra.Algebra k) (x : MaoLuDerivedTensor.DPic A) :
    toSkeleton ((toDerivedBimodule A A).obj (dpicResolvingRepresentative A x)) = x.val :=
  (toSkeleton_eq_toSkeleton_iff.mpr ⟨leftProjectiveBimoduleModelDerivedIso (dpicRawRepresentative A x)⟩).trans
    (dpicRawRepresentative_class A x)

theorem dpicResolvingRepresentative_projective (A : DGAlgebra.Algebra k)
    (x : MaoLuDerivedTensor.DPic A) :
    IsKProjective (InternalBimodule.toLeftModule (dpicResolvingRepresentative A x)) :=
  leftProjectiveBimoduleModel_projective _

theorem dpicResolvingRepresentative_compact (A : DGAlgebra.Algebra k)
    (x : MaoLuDerivedTensor.DPic A) :
    MaoLuCompact.IsCompact.{1,1,0}
      ((toDerived A).obj (InternalBimodule.toLeftModule (dpicResolvingRepresentative A x))) :=
  strictDPicRepresentative_left_compact A x _ (dpicResolvingRepresentative_class A x)

end
end MaoLuBimoduleBidual
