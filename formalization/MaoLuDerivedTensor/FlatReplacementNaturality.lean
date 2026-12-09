import MaoLuDerivedTensor.FlatReplacement

namespace MaoLuDerivedTensor
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {k : Type u} [Field k] (A : DGAlgebra.Algebra k)

def flatReplacementTransition {M N : FlatBimodule A} (f : M ⟶ N) :
    flatReplacementModule A M ⟶ flatReplacementModule A N :=
  homotopyRepresentative ((projectiveDerivedSection (MaoLuBimod.enveloping A A)).map
    ((flatStrictToDerived A).map f))

theorem flatReplacementTransition_class {M N : FlatBimodule A} (f : M ⟶ N) :
    (toModuleHomotopy (MaoLuBimod.enveloping A A)).map (flatReplacementTransition A f)=
      (projectiveDerivedSection (MaoLuBimod.enveloping A A)).map ((flatStrictToDerived A).map f) :=
  homotopyRepresentative_spec _

theorem flatReplacementMap_naturality_homotopy {M N : FlatBimodule A} (f : M ⟶ N) :
    ModuleHomotopic (flatReplacementTransition A f ≫ flatReplacementMap A N)
      (flatReplacementMap A M ≫ (MaoLuBimod.toEnvelopingFunctor A A).map f) := by
  apply (toModuleHomotopy_map_eq_iff _ _ _).1
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
    flatReplacementTransition_class,flatReplacementMap_class,flatReplacementMap_class]
  exact (projectiveDerivedSectionAdjunction (MaoLuBimod.enveloping A A)).counit.naturality
    ((toModuleHomotopy (MaoLuBimod.enveloping A A)).map ((MaoLuBimod.toEnvelopingFunctor A A).map f))

theorem derivedToFlat_map_strict {M N : FlatBimodule A} (f : M ⟶ N) :
    (derivedToFlat A).map ((flatStrictToDerived A).map f)=
      (toFlatDerived A).map (flatEMap A
        (fromEnveloping_kFlat A A (flatReplacementModule A M) (flatReplacement_projective A M))
        (fromEnveloping_kFlat A A (flatReplacementModule A N) (flatReplacement_projective A N))
        (flatReplacementTransition A f)) := rfl

theorem flatApproximationMap_naturality {M N : FlatBimodule A} (f : M ⟶ N) :
    (derivedToFlat A).map ((flatStrictToDerived A).map f) ≫ flatApproximationMap A N=
      flatApproximationMap A M ≫ (toFlatDerived A).map f := by
  let hM := fromEnveloping_kFlat A A (flatReplacementModule A M) (flatReplacement_projective A M)
  let hN := fromEnveloping_kFlat A A (flatReplacementModule A N) (flatReplacement_projective A N)
  have hh := flat_map_eq_of_homotopic A (flatReplacement_projective A M) (flatFromToProof A N)
    (flatReplacementMap_naturality_homotopy A f)
  rw [derivedToFlat_map_strict]
  change (toFlatDerived A).map (flatEMap A hM hN (flatReplacementTransition A f)) ≫
      ((toFlatDerived A).map (flatEMap A hN (flatFromToProof A N) (flatReplacementMap A N)) ≫
        (toFlatDerived A).map (flatFromToIso A N).hom)=
    ((toFlatDerived A).map (flatEMap A hM (flatFromToProof A M) (flatReplacementMap A M)) ≫
      (toFlatDerived A).map (flatFromToIso A M).hom) ≫ (toFlatDerived A).map f
  rw [← Category.assoc,← CategoryTheory.Functor.map_comp,flatEMap_comp,hh]
  rw [← flatEMap_comp A hM (flatFromToProof A M) (flatFromToProof A N),
    CategoryTheory.Functor.map_comp,Category.assoc,← CategoryTheory.Functor.map_comp,
    flatFromToIso_naturality,CategoryTheory.Functor.map_comp,← Category.assoc]

def flatStrictApproximationIso : flatStrictToDerived A ⋙ derivedToFlat A ≅ toFlatDerived A :=
  NatIso.ofComponents (fun M => asIso (flatApproximationMap A M)) (by
    intro M N f
    exact flatApproximationMap_naturality A f)

end
end MaoLuDerivedTensor
