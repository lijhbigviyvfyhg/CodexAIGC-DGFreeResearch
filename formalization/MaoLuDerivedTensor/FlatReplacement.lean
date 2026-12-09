import MaoLuDerivedTensor.FlatDerivedComparison

namespace MaoLuDerivedTensor
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {k : Type u} [Field k] (A : DGAlgebra.Algebra k)

theorem bimodule_kFlat_of_iso {B C : DGAlgebra.Algebra k} {M N : Bimod B C}
    (e : M ≅ N) (hN : IsBimoduleKFlat N) : IsBimoduleKFlat M :=
  ⟨isKFlat_of_iso ((MaoLuBimod.forgetRightAction B C).mapIso e) hN.1,
    isRightKFlat_of_iso ((forgetLeftAction B C).mapIso e) hN.2⟩

def flatFromToProof (M : FlatBimodule A) :
    IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod (MaoLuBimod.toEnvelopingModule M.obj)) :=
  bimodule_kFlat_of_iso (MaoLuBimod.fromToIso M.obj) M.property

def flatFromToIso (M : FlatBimodule A) :
    flatEObject A (MaoLuBimod.toEnvelopingModule M.obj) (flatFromToProof A M) ≅ M :=
  (flatBimodProperty A).isoMk (MaoLuBimod.fromToIso M.obj)

theorem flatFromToIso_naturality {M N : FlatBimodule A} (f : M ⟶ N) :
    flatEMap A (flatFromToProof A M) (flatFromToProof A N) ((MaoLuBimod.toEnvelopingFunctor A A).map f) ≫
      (flatFromToIso A N).hom = (flatFromToIso A M).hom ≫ f :=
  (MaoLuBimod.envelopingEquivalence A A).unitIso.inv.naturality f

def flatReplacementModule (M : FlatBimodule A) : LeftModule (MaoLuBimod.enveloping A A) :=
  ((projectiveDerivedSection (MaoLuBimod.enveloping A A)).obj ((flatStrictToDerived A).obj M)).as

theorem flatReplacement_projective (M : FlatBimodule A) : IsKProjective (flatReplacementModule A M) :=
  (isKProjective_iff _).2 (projectiveDerivedSection_projective _ _)

def flatReplacementMap (M : FlatBimodule A) :
    flatReplacementModule A M ⟶ MaoLuBimod.toEnvelopingModule M.obj :=
  homotopyRepresentative ((projectiveDerivedSectionAdjunction (MaoLuBimod.enveloping A A)).counit.app
    ((toModuleHomotopy (MaoLuBimod.enveloping A A)).obj (MaoLuBimod.toEnvelopingModule M.obj)))

theorem flatReplacementMap_class (M : FlatBimodule A) :
    (toModuleHomotopy (MaoLuBimod.enveloping A A)).map (flatReplacementMap A M)=
      (projectiveDerivedSectionAdjunction (MaoLuBimod.enveloping A A)).counit.app
        ((toModuleHomotopy (MaoLuBimod.enveloping A A)).obj (MaoLuBimod.toEnvelopingModule M.obj)) :=
  homotopyRepresentative_spec _

theorem flatReplacementMap_quasiIso (M : FlatBimodule A) : IsQuasiIso (flatReplacementMap A M) := by
  apply (toModuleHomotopy_mem_quasiIso_iff _ _).1
  rw [flatReplacementMap_class]
  exact projectiveDerivedSectionCounit_quasiIso _ _

def flatApproximationMap (M : FlatBimodule A) :
    (derivedToFlat A).obj ((flatStrictToDerived A).obj M) ⟶ (toFlatDerived A).obj M :=
  (toFlatDerived A).map (flatEMap A
    (fromEnveloping_kFlat A A (flatReplacementModule A M) (flatReplacement_projective A M))
    (flatFromToProof A M) (flatReplacementMap A M)) ≫
      (toFlatDerived A).map (flatFromToIso A M).hom

instance flatApproximationMap_isIso (M : FlatBimodule A) : IsIso (flatApproximationMap A M) := by
  let p := flatEMap A
    (fromEnveloping_kFlat A A (flatReplacementModule A M) (flatReplacement_projective A M))
    (flatFromToProof A M) (flatReplacementMap A M)
  have hp : flatQuasiIsomorphisms A p := flatReplacementMap_quasiIso A M
  letI : IsIso ((toFlatDerived A).map p) := Localization.inverts _ _ p hp
  change IsIso ((toFlatDerived A).map p ≫ (toFlatDerived A).map (flatFromToIso A M).hom)
  infer_instance

end
end MaoLuDerivedTensor
