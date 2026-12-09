import MaoLuDerivedPairs.FlatDerivedComparison

namespace MaoLuDerivedPairs
open CategoryTheory HomologicalComplex DGAlgebra
open MaoLuDerivedTensor
noncomputable section
universe u
variable {k : Type u} [Field k] (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k)

theorem bimodule_kFlat_of_iso {B C : DGAlgebra.Algebra k} {M N : Bimod B C}
    (e : M ≅ N) (hN : IsBimoduleKFlat N) : IsBimoduleKFlat M :=
  ⟨isKFlat_of_iso ((MaoLuBimod.forgetRightAction B C).mapIso e) hN.1,
    isRightKFlat_of_iso ((forgetLeftAction B C).mapIso e) hN.2⟩

def flatFromToProof (M : FlatBimodule p) :
    IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod (MaoLuBimod.toEnvelopingModule M.obj)) :=
  bimodule_kFlat_of_iso (MaoLuBimod.fromToIso M.obj) M.property

def flatFromToIso (M : FlatBimodule p) :
    flatEObject p (MaoLuBimod.toEnvelopingModule M.obj) (flatFromToProof p M) ≅ M :=
  (flatBimodProperty p).isoMk (MaoLuBimod.fromToIso M.obj)

theorem flatFromToIso_naturality {M N : FlatBimodule p} (f : M ⟶ N) :
    flatEMap p (flatFromToProof p M) (flatFromToProof p N) ((MaoLuBimod.toEnvelopingFunctor p.1 p.2).map f) ≫
      (flatFromToIso p N).hom = (flatFromToIso p M).hom ≫ f :=
  (MaoLuBimod.envelopingEquivalence p.1 p.2).unitIso.inv.naturality f

def flatReplacementModule (M : FlatBimodule p) : LeftModule (MaoLuBimod.enveloping p.1 p.2) :=
  ((projectiveDerivedSection (MaoLuBimod.enveloping p.1 p.2)).obj ((flatStrictToDerived p).obj M)).as

theorem flatReplacement_projective (M : FlatBimodule p) : IsKProjective (flatReplacementModule p M) :=
  (isKProjective_iff _).2 (projectiveDerivedSection_projective _ _)

def flatReplacementMap (M : FlatBimodule p) :
    flatReplacementModule p M ⟶ MaoLuBimod.toEnvelopingModule M.obj :=
  homotopyRepresentative ((projectiveDerivedSectionAdjunction (MaoLuBimod.enveloping p.1 p.2)).counit.app
    ((toModuleHomotopy (MaoLuBimod.enveloping p.1 p.2)).obj (MaoLuBimod.toEnvelopingModule M.obj)))

theorem flatReplacementMap_class (M : FlatBimodule p) :
    (toModuleHomotopy (MaoLuBimod.enveloping p.1 p.2)).map (flatReplacementMap p M)=
      (projectiveDerivedSectionAdjunction (MaoLuBimod.enveloping p.1 p.2)).counit.app
        ((toModuleHomotopy (MaoLuBimod.enveloping p.1 p.2)).obj (MaoLuBimod.toEnvelopingModule M.obj)) :=
  homotopyRepresentative_spec _

theorem flatReplacementMap_quasiIso (M : FlatBimodule p) : IsQuasiIso (flatReplacementMap p M) := by
  apply (toModuleHomotopy_mem_quasiIso_iff _ _).1
  rw [flatReplacementMap_class]
  exact projectiveDerivedSectionCounit_quasiIso _ _

def flatApproximationMap (M : FlatBimodule p) :
    (derivedToFlat p).obj ((flatStrictToDerived p).obj M) ⟶ (toFlatDerived p).obj M :=
  (toFlatDerived p).map (flatEMap p
    (fromEnveloping_kFlat p.1 p.2 (flatReplacementModule p M) (flatReplacement_projective p M))
    (flatFromToProof p M) (flatReplacementMap p M)) ≫
      (toFlatDerived p).map (flatFromToIso p M).hom

instance flatApproximationMap_isIso (M : FlatBimodule p) : IsIso (flatApproximationMap p M) := by
  let replacement := flatEMap p
    (fromEnveloping_kFlat p.1 p.2 (flatReplacementModule p M) (flatReplacement_projective p M))
    (flatFromToProof p M) (flatReplacementMap p M)
  have hp : flatQuasiIsomorphisms p replacement := flatReplacementMap_quasiIso p M
  letI : IsIso ((toFlatDerived p).map replacement) := Localization.inverts _ _ replacement hp
  change IsIso ((toFlatDerived p).map replacement ≫ (toFlatDerived p).map (flatFromToIso p M).hom)
  infer_instance

end
end MaoLuDerivedPairs
