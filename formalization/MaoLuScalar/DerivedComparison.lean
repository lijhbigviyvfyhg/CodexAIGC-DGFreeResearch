import MaoLuScalar.ProjectiveExtension

namespace MaoLuScalar
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def restrictionToHomotopyDerived (f : A ⟶ B) : Derived B ⥤ HomotopyDerived A :=
  derivedRestrictScalars f ⋙ (derivedEquivalence A).functor

def strictRestrictionFactors (f : A ⟶ B) :
    toDerived B ⋙ restrictionToHomotopyDerived f ≅ restrictScalars f ⋙ strictToHomotopyDerived A :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedRestrictScalarsFactors f) (derivedEquivalence A).functor ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (restrictScalars f) (derivedEquivalenceFunctorFactors A)

def projectiveRestrictionIso (f : A ⟶ B) (hf : QuasiIso f.hom) (P : KProjectiveCategory A) :
    (restrictionToHomotopyDerived f).obj ((projectiveExtension f hf).obj P) ≅
      (kProjectiveDerivedEquivalenceAll A).functor.obj P := by
  let η := (strictToHomotopyDerived A).map (extensionUnit f P.obj.as)
  haveI : IsIso η := (strictToHomotopyDerived_map_isIso_iff A _).2
    (extensionUnit_quasiIso f hf P.obj.as ((isKProjective_iff _).2 P.property))
  exact (strictRestrictionFactors f).app (extendObj f P.obj.as) ≪≫ (asIso η).symm

def projectiveRestrictionComparison (f : A ⟶ B) (hf : QuasiIso f.hom) :
    projectiveExtension f hf ⋙ restrictionToHomotopyDerived f ≅
      (kProjectiveDerivedEquivalenceAll A).functor :=
  NatIso.ofComponents (projectiveRestrictionIso f hf) (by
    intro P N g
    let T := strictToHomotopyDerived A
    let u := homotopyRep g
    haveI : IsIso (T.map (extensionUnit f P.obj.as)) :=
      (strictToHomotopyDerived_map_isIso_iff A _).2
        (extensionUnit_quasiIso f hf _ ((isKProjective_iff _).2 P.property))
    haveI : IsIso (T.map (extensionUnit f N.obj.as)) :=
      (strictToHomotopyDerived_map_isIso_iff A _).2
        (extensionUnit_quasiIso f hf _ ((isKProjective_iff _).2 N.property))
    have hn := (strictRestrictionFactors f).hom.naturality (extendMap f u)
    change (restrictionToHomotopyDerived f).map ((toDerived B).map (extendMap f u)) ≫
        (strictRestrictionFactors f).hom.app (extendObj f N.obj.as)=
      (strictRestrictionFactors f).hom.app (extendObj f P.obj.as) ≫
        T.map ((restrictScalars f).map (extendMap f u)) at hn
    dsimp only [projectiveRestrictionIso,Iso.trans_hom,Iso.symm_hom]
    change (restrictionToHomotopyDerived f).map ((toDerived B).map (extendMap f u)) ≫
        ((strictRestrictionFactors f).hom.app (extendObj f N.obj.as) ≫
          inv (T.map (extensionUnit f N.obj.as)))=
      ((strictRestrictionFactors f).hom.app (extendObj f P.obj.as) ≫
        inv (T.map (extensionUnit f P.obj.as))) ≫
          (kProjectiveDerivedEquivalenceAll A).functor.map g
    rw [← Category.assoc,hn,Category.assoc]
    simp only [Category.assoc]
    apply congrArg (fun z : T.obj ((restrictScalars f).obj (extendObj f P.obj.as)) ⟶ T.obj N.obj.as =>
      (strictRestrictionFactors f).hom.app (extendObj f P.obj.as) ≫ z)
    have hg : T.map u=(kProjectiveDerivedEquivalenceAll A).functor.map g := by
      change (homotopyToDerived A).map ((toModuleHomotopy A).map u)=_
      rw [homotopyRep_spec]
      rfl
    have hu := congrArg (fun z => T.map z) (extensionUnit_naturality f u)
    change T.map (u ≫ extensionUnit f N.obj.as)=
      T.map (extensionUnit f P.obj.as ≫ (restrictScalars f).map (extendMap f u)) at hu
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,hg] at hu
    calc
      T.map ((restrictScalars f).map (extendMap f u)) ≫ inv (T.map (extensionUnit f N.obj.as)) =
        inv (T.map (extensionUnit f P.obj.as)) ≫
          (T.map (extensionUnit f P.obj.as) ≫ T.map ((restrictScalars f).map (extendMap f u))) ≫
            inv (T.map (extensionUnit f N.obj.as)) := by simp
      _ = inv (T.map (extensionUnit f P.obj.as)) ≫
          ((kProjectiveDerivedEquivalenceAll A).functor.map g ≫ T.map (extensionUnit f N.obj.as)) ≫
            inv (T.map (extensionUnit f N.obj.as)) := by rw [← hu]
      _ = _ := by simp only [Category.assoc,IsIso.hom_inv_id,Category.comp_id])

def derivedExtensionUnitIso (f : A ⟶ B) (hf : QuasiIso f.hom) :
    derivedExtension f hf ⋙ restrictionToHomotopyDerived f ≅ 𝟭 (HomotopyDerived A) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (kProjectiveDerivedEquivalenceAll A).inverse
      (projectiveRestrictionComparison f hf) ≪≫
    (kProjectiveDerivedEquivalenceAll A).counitIso

end
end MaoLuScalar
