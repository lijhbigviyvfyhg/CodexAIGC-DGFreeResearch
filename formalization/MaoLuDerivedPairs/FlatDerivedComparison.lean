import MaoLuDerivedPairs.ProjectiveFlatFunctor

namespace MaoLuDerivedPairs
open CategoryTheory HomologicalComplex DGAlgebra
open MaoLuDerivedTensor
noncomputable section
universe u
variable {k : Type u} [Field k] (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k)

def flatStrictToDerived : FlatBimodule p ⥤ HomotopyDerived (MaoLuBimod.enveloping p.1 p.2) :=
  (flatBimodProperty p).ι ⋙ MaoLuBimod.toEnvelopingFunctor p.1 p.2 ⋙
    strictToHomotopyDerived (MaoLuBimod.enveloping p.1 p.2)

theorem flatStrictToDerived_inverts : (flatQuasiIsomorphisms p).IsInvertedBy (flatStrictToDerived p) := by
  intro M N f hf
  exact (strictToHomotopyDerived_map_isIso_iff _ _).2 hf

def flatToDerived : FlatDerivedBimodule p ⥤ HomotopyDerived (MaoLuBimod.enveloping p.1 p.2) :=
  Localization.lift _ (flatStrictToDerived_inverts p) (toFlatDerived p)

def flatToDerivedFactors : toFlatDerived p ⋙ flatToDerived p ≅ flatStrictToDerived p :=
  Localization.fac _ (flatStrictToDerived_inverts p) (toFlatDerived p)

def flatObjectDerivedIso (P : LeftModule (MaoLuBimod.enveloping p.1 p.2))
    (hP : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P)) :
    (flatToDerived p).obj ((toFlatDerived p).obj (flatEObject p P hP)) ≅
      (strictToHomotopyDerived (MaoLuBimod.enveloping p.1 p.2)).obj P :=
  (flatToDerivedFactors p).app (flatEObject p P hP) ≪≫
    (strictToHomotopyDerived (MaoLuBimod.enveloping p.1 p.2)).mapIso (MaoLuBimod.toFromIso P)

theorem flatObjectDerivedIso_naturality {P N : LeftModule (MaoLuBimod.enveloping p.1 p.2)}
    (hP : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P))
    (hN : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod N)) (f : P ⟶ N) :
    (flatToDerived p).map ((toFlatDerived p).map (flatEMap p hP hN f)) ≫
      (flatObjectDerivedIso p N hN).hom = (flatObjectDerivedIso p P hP).hom ≫
        (strictToHomotopyDerived (MaoLuBimod.enveloping p.1 p.2)).map f := by
  let D := strictToHomotopyDerived (MaoLuBimod.enveloping p.1 p.2)
  have hn := (flatToDerivedFactors p).hom.naturality (flatEMap p hP hN f)
  change (flatToDerived p).map ((toFlatDerived p).map (flatEMap p hP hN f)) ≫
      (flatToDerivedFactors p).hom.app (flatEObject p N hN)=
    (flatToDerivedFactors p).hom.app (flatEObject p P hP) ≫
      D.map ((MaoLuBimod.toEnvelopingFunctor p.1 p.2).map ((MaoLuBimod.fromEnvelopingFunctor p.1 p.2).map f)) at hn
  change (flatToDerived p).map ((toFlatDerived p).map (flatEMap p hP hN f)) ≫
      ((flatToDerivedFactors p).hom.app (flatEObject p N hN) ≫ D.map (MaoLuBimod.toFromIso N).hom)=
    ((flatToDerivedFactors p).hom.app (flatEObject p P hP) ≫ D.map (MaoLuBimod.toFromIso P).hom) ≫ D.map f
  rw [← Category.assoc,hn,Category.assoc,Category.assoc,← CategoryTheory.Functor.map_comp]
  have ht := (MaoLuBimod.envelopingEquivalence p.1 p.2).counitIso.hom.naturality f
  change (MaoLuBimod.toEnvelopingFunctor p.1 p.2).map
      ((MaoLuBimod.fromEnvelopingFunctor p.1 p.2).map f) ≫ (MaoLuBimod.toFromIso N).hom=
    (MaoLuBimod.toFromIso P).hom ≫ f at ht
  change _ ≫ D.map ((MaoLuBimod.toEnvelopingFunctor p.1 p.2).map
    ((MaoLuBimod.fromEnvelopingFunctor p.1 p.2).map f) ≫ (MaoLuBimod.toFromIso N).hom)=_
  rw [ht,CategoryTheory.Functor.map_comp]

def projectiveFlatDerivedComparison : projectiveToFlatDerived p ⋙ flatToDerived p ≅
    (kProjectiveDerivedEquivalenceAll (MaoLuBimod.enveloping p.1 p.2)).functor :=
  NatIso.ofComponents (fun P => flatObjectDerivedIso p P.obj.as (projectiveFlatProof p P)) (by
    intro P N f
    change (flatToDerived p).map ((toFlatDerived p).map
      (flatEMap p (projectiveFlatProof p P) (projectiveFlatProof p N) (homotopyRepresentative f))) ≫ _=_
    rw [flatObjectDerivedIso_naturality]
    congr 1
    change (homotopyToDerived (MaoLuBimod.enveloping p.1 p.2)).map
      ((toModuleHomotopy (MaoLuBimod.enveloping p.1 p.2)).map (homotopyRepresentative f))=_
    rw [homotopyRepresentative_spec]
    rfl)

def derivedToFlat : HomotopyDerived (MaoLuBimod.enveloping p.1 p.2) ⥤ FlatDerivedBimodule p :=
  (kProjectiveDerivedEquivalenceAll (MaoLuBimod.enveloping p.1 p.2)).inverse ⋙ projectiveToFlatDerived p

def derivedFlatCounit : derivedToFlat p ⋙ flatToDerived p ≅ 𝟭 _ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (kProjectiveDerivedEquivalenceAll (MaoLuBimod.enveloping p.1 p.2)).inverse
      (projectiveFlatDerivedComparison p) ≪≫
    (kProjectiveDerivedEquivalenceAll (MaoLuBimod.enveloping p.1 p.2)).counitIso

end
end MaoLuDerivedPairs
