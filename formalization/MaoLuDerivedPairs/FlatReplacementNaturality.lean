import MaoLuDerivedPairs.FlatReplacement

namespace MaoLuDerivedPairs
open CategoryTheory HomologicalComplex DGAlgebra
open MaoLuDerivedTensor
noncomputable section
universe u
variable {k : Type u} [Field k] (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k)

def flatReplacementTransition {M N : FlatBimodule p} (f : M ⟶ N) :
    flatReplacementModule p M ⟶ flatReplacementModule p N :=
  homotopyRepresentative ((projectiveDerivedSection (MaoLuBimod.enveloping p.1 p.2)).map
    ((flatStrictToDerived p).map f))

theorem flatReplacementTransition_class {M N : FlatBimodule p} (f : M ⟶ N) :
    (toModuleHomotopy (MaoLuBimod.enveloping p.1 p.2)).map (flatReplacementTransition p f)=
      (projectiveDerivedSection (MaoLuBimod.enveloping p.1 p.2)).map ((flatStrictToDerived p).map f) :=
  homotopyRepresentative_spec _

theorem flatReplacementMap_naturality_homotopy {M N : FlatBimodule p} (f : M ⟶ N) :
    ModuleHomotopic (flatReplacementTransition p f ≫ flatReplacementMap p N)
      (flatReplacementMap p M ≫ (MaoLuBimod.toEnvelopingFunctor p.1 p.2).map f) := by
  apply (toModuleHomotopy_map_eq_iff _ _ _).1
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
    flatReplacementTransition_class,flatReplacementMap_class,flatReplacementMap_class]
  exact (projectiveDerivedSectionAdjunction (MaoLuBimod.enveloping p.1 p.2)).counit.naturality
    ((toModuleHomotopy (MaoLuBimod.enveloping p.1 p.2)).map ((MaoLuBimod.toEnvelopingFunctor p.1 p.2).map f))

theorem derivedToFlat_map_strict {M N : FlatBimodule p} (f : M ⟶ N) :
    (derivedToFlat p).map ((flatStrictToDerived p).map f)=
      (toFlatDerived p).map (flatEMap p
        (fromEnveloping_kFlat p.1 p.2 (flatReplacementModule p M) (flatReplacement_projective p M))
        (fromEnveloping_kFlat p.1 p.2 (flatReplacementModule p N) (flatReplacement_projective p N))
        (flatReplacementTransition p f)) := rfl

theorem flatApproximationMap_naturality {M N : FlatBimodule p} (f : M ⟶ N) :
    (derivedToFlat p).map ((flatStrictToDerived p).map f) ≫ flatApproximationMap p N=
      flatApproximationMap p M ≫ (toFlatDerived p).map f := by
  let hM := fromEnveloping_kFlat p.1 p.2 (flatReplacementModule p M) (flatReplacement_projective p M)
  let hN := fromEnveloping_kFlat p.1 p.2 (flatReplacementModule p N) (flatReplacement_projective p N)
  have hh := flat_map_eq_of_homotopic p (flatReplacement_projective p M) (flatFromToProof p N)
    (flatReplacementMap_naturality_homotopy p f)
  rw [derivedToFlat_map_strict]
  change (toFlatDerived p).map (flatEMap p hM hN (flatReplacementTransition p f)) ≫
      ((toFlatDerived p).map (flatEMap p hN (flatFromToProof p N) (flatReplacementMap p N)) ≫
        (toFlatDerived p).map (flatFromToIso p N).hom)=
    ((toFlatDerived p).map (flatEMap p hM (flatFromToProof p M) (flatReplacementMap p M)) ≫
      (toFlatDerived p).map (flatFromToIso p M).hom) ≫ (toFlatDerived p).map f
  rw [← Category.assoc,← CategoryTheory.Functor.map_comp,flatEMap_comp,hh]
  rw [← flatEMap_comp p hM (flatFromToProof p M) (flatFromToProof p N),
    CategoryTheory.Functor.map_comp,Category.assoc,← CategoryTheory.Functor.map_comp,
    flatFromToIso_naturality,CategoryTheory.Functor.map_comp,← Category.assoc]

def flatStrictApproximationIso : flatStrictToDerived p ⋙ derivedToFlat p ≅ toFlatDerived p :=
  NatIso.ofComponents (fun M => asIso (flatApproximationMap p M)) (by
    intro M N f
    exact flatApproximationMap_naturality p f)

end
end MaoLuDerivedPairs
