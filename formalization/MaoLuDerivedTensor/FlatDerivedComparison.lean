import MaoLuDerivedTensor.ProjectiveFlatFunctor

namespace MaoLuDerivedTensor
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {k : Type u} [Field k] (A : DGAlgebra.Algebra k)

def flatStrictToDerived : FlatBimodule A ⥤ HomotopyDerived (MaoLuBimod.enveloping A A) :=
  (flatBimodProperty A).ι ⋙ MaoLuBimod.toEnvelopingFunctor A A ⋙
    strictToHomotopyDerived (MaoLuBimod.enveloping A A)

theorem flatStrictToDerived_inverts : (flatQuasiIsomorphisms A).IsInvertedBy (flatStrictToDerived A) := by
  intro M N f hf
  exact (strictToHomotopyDerived_map_isIso_iff _ _).2 hf

def flatToDerived : FlatDerivedBimodule A ⥤ HomotopyDerived (MaoLuBimod.enveloping A A) :=
  Localization.lift _ (flatStrictToDerived_inverts A) (toFlatDerived A)

def flatToDerivedFactors : toFlatDerived A ⋙ flatToDerived A ≅ flatStrictToDerived A :=
  Localization.fac _ (flatStrictToDerived_inverts A) (toFlatDerived A)

def flatObjectDerivedIso (P : LeftModule (MaoLuBimod.enveloping A A))
    (hP : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P)) :
    (flatToDerived A).obj ((toFlatDerived A).obj (flatEObject A P hP)) ≅
      (strictToHomotopyDerived (MaoLuBimod.enveloping A A)).obj P :=
  (flatToDerivedFactors A).app (flatEObject A P hP) ≪≫
    (strictToHomotopyDerived (MaoLuBimod.enveloping A A)).mapIso (MaoLuBimod.toFromIso P)

theorem flatObjectDerivedIso_naturality {P N : LeftModule (MaoLuBimod.enveloping A A)}
    (hP : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod P))
    (hN : IsBimoduleKFlat (MaoLuBimod.fromEnvelopingBimod N)) (f : P ⟶ N) :
    (flatToDerived A).map ((toFlatDerived A).map (flatEMap A hP hN f)) ≫
      (flatObjectDerivedIso A N hN).hom = (flatObjectDerivedIso A P hP).hom ≫
        (strictToHomotopyDerived (MaoLuBimod.enveloping A A)).map f := by
  let D := strictToHomotopyDerived (MaoLuBimod.enveloping A A)
  have hn := (flatToDerivedFactors A).hom.naturality (flatEMap A hP hN f)
  change (flatToDerived A).map ((toFlatDerived A).map (flatEMap A hP hN f)) ≫
      (flatToDerivedFactors A).hom.app (flatEObject A N hN)=
    (flatToDerivedFactors A).hom.app (flatEObject A P hP) ≫
      D.map ((MaoLuBimod.toEnvelopingFunctor A A).map ((MaoLuBimod.fromEnvelopingFunctor A A).map f)) at hn
  change (flatToDerived A).map ((toFlatDerived A).map (flatEMap A hP hN f)) ≫
      ((flatToDerivedFactors A).hom.app (flatEObject A N hN) ≫ D.map (MaoLuBimod.toFromIso N).hom)=
    ((flatToDerivedFactors A).hom.app (flatEObject A P hP) ≫ D.map (MaoLuBimod.toFromIso P).hom) ≫ D.map f
  rw [← Category.assoc,hn,Category.assoc,Category.assoc,← CategoryTheory.Functor.map_comp]
  have ht := (MaoLuBimod.envelopingEquivalence A A).counitIso.hom.naturality f
  change (MaoLuBimod.toEnvelopingFunctor A A).map
      ((MaoLuBimod.fromEnvelopingFunctor A A).map f) ≫ (MaoLuBimod.toFromIso N).hom=
    (MaoLuBimod.toFromIso P).hom ≫ f at ht
  change _ ≫ D.map ((MaoLuBimod.toEnvelopingFunctor A A).map
    ((MaoLuBimod.fromEnvelopingFunctor A A).map f) ≫ (MaoLuBimod.toFromIso N).hom)=_
  rw [ht,CategoryTheory.Functor.map_comp]

def projectiveFlatDerivedComparison : projectiveToFlatDerived A ⋙ flatToDerived A ≅
    (kProjectiveDerivedEquivalenceAll (MaoLuBimod.enveloping A A)).functor :=
  NatIso.ofComponents (fun P => flatObjectDerivedIso A P.obj.as (projectiveFlatProof A P)) (by
    intro P N f
    change (flatToDerived A).map ((toFlatDerived A).map
      (flatEMap A (projectiveFlatProof A P) (projectiveFlatProof A N) (homotopyRepresentative f))) ≫ _=_
    rw [flatObjectDerivedIso_naturality]
    congr 1
    change (homotopyToDerived (MaoLuBimod.enveloping A A)).map
      ((toModuleHomotopy (MaoLuBimod.enveloping A A)).map (homotopyRepresentative f))=_
    rw [homotopyRepresentative_spec]
    rfl)

def derivedToFlat : HomotopyDerived (MaoLuBimod.enveloping A A) ⥤ FlatDerivedBimodule A :=
  (kProjectiveDerivedEquivalenceAll (MaoLuBimod.enveloping A A)).inverse ⋙ projectiveToFlatDerived A

def derivedFlatCounit : derivedToFlat A ⋙ flatToDerived A ≅ 𝟭 _ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (kProjectiveDerivedEquivalenceAll (MaoLuBimod.enveloping A A)).inverse
      (projectiveFlatDerivedComparison A) ≪≫
    (kProjectiveDerivedEquivalenceAll (MaoLuBimod.enveloping A A)).counitIso

end
end MaoLuDerivedTensor
