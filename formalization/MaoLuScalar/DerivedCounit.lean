import MaoLuScalar.DerivedComparison

namespace MaoLuScalar
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def scalarReplacement (f : A ⟶ B) (N : LeftModule B) : LeftModule A :=
  ((projectiveDerivedSection A).obj ((strictToHomotopyDerived A).obj ((restrictScalars f).obj N))).as

theorem scalarReplacement_projective (f : A ⟶ B) (N : LeftModule B) :
    IsKProjective (scalarReplacement f N) :=
  (isKProjective_iff _).2 (projectiveDerivedSection_projective A _)

def scalarReplacementMap (f : A ⟶ B) (N : LeftModule B) :
    scalarReplacement f N ⟶ (restrictScalars f).obj N :=
  homotopyRep ((projectiveDerivedSectionAdjunction A).counit.app
    ((toModuleHomotopy A).obj ((restrictScalars f).obj N)))

theorem scalarReplacementMap_class (f : A ⟶ B) (N : LeftModule B) :
    (toModuleHomotopy A).map (scalarReplacementMap f N)=
      (projectiveDerivedSectionAdjunction A).counit.app
        ((toModuleHomotopy A).obj ((restrictScalars f).obj N)) := homotopyRep_spec _

theorem scalarReplacementMap_quasiIso (f : A ⟶ B) (N : LeftModule B) :
    IsQuasiIso (scalarReplacementMap f N) := by
  apply (toModuleHomotopy_mem_quasiIso_iff _ _).1
  rw [scalarReplacementMap_class]
  exact projectiveDerivedSectionCounit_quasiIso _ _

def scalarApproximation (f : A ⟶ B) (N : LeftModule B) : extendObj f (scalarReplacement f N) ⟶ N :=
  extendMap f (scalarReplacementMap f N) ≫ extensionCounit f N

theorem scalarApproximation_unit (f : A ⟶ B) (N : LeftModule B) :
    extensionUnit f (scalarReplacement f N) ≫ (restrictScalars f).map (scalarApproximation f N)=
      scalarReplacementMap f N := by
  change extensionUnit f (scalarReplacement f N) ≫
    (restrictScalars f).map (extendMap f (scalarReplacementMap f N) ≫ extensionCounit f N)=_
  rw [CategoryTheory.Functor.map_comp,← Category.assoc,← extensionUnit_naturality,Category.assoc]
  apply Mod_.hom_ext
  change (scalarReplacementMap f N).hom ≫ ((extensionUnit f ((restrictScalars f).obj N)).hom ≫
    (extensionCounit f N).hom)=_
  rw [extensionUnit_hom,extensionUnit_counit]
  exact Category.comp_id _

theorem scalarApproximation_quasiIso (f : A ⟶ B) (hf : QuasiIso f.hom) (N : LeftModule B) :
    IsQuasiIso (scalarApproximation f N) := by
  haveI : QuasiIso (extensionUnit f (scalarReplacement f N)).hom :=
    extensionUnit_quasiIso f hf _ (scalarReplacement_projective f N)
  haveI : QuasiIso ((extensionUnit f (scalarReplacement f N)).hom ≫ (scalarApproximation f N).hom) := by
    have he := congrArg (fun g => g.hom) (scalarApproximation_unit f N)
    change (extensionUnit f (scalarReplacement f N)).hom ≫ (scalarApproximation f N).hom=
      (scalarReplacementMap f N).hom at he
    rw [he]
    exact scalarReplacementMap_quasiIso f N
  exact _root_.quasiIso_of_comp_left (extensionUnit f (scalarReplacement f N)).hom (scalarApproximation f N).hom

def scalarReplacementTransition (f : A ⟶ B) {M N : LeftModule B} (g : M ⟶ N) :
    scalarReplacement f M ⟶ scalarReplacement f N :=
  homotopyRep ((projectiveDerivedSection A).map
    ((strictToHomotopyDerived A).map ((restrictScalars f).map g)))

theorem scalarReplacementMap_naturality (f : A ⟶ B) {M N : LeftModule B} (g : M ⟶ N) :
    ModuleHomotopic (scalarReplacementTransition f g ≫ scalarReplacementMap f N)
      (scalarReplacementMap f M ≫ (restrictScalars f).map g) := by
  apply (toModuleHomotopy_map_eq_iff _ _ _).1
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
    scalarReplacementMap_class,scalarReplacementMap_class]
  change (toModuleHomotopy A).map (homotopyRep _) ≫ _=_
  rw [homotopyRep_spec]
  exact (projectiveDerivedSectionAdjunction A).counit.naturality
    ((toModuleHomotopy A).map ((restrictScalars f).map g))

theorem scalarApproximation_naturality (f : A ⟶ B) (hf : QuasiIso f.hom)
    {M N : LeftModule B} (g : M ⟶ N) :
    (toDerived B).map (extendMap f (scalarReplacementTransition f g)) ≫
      (toDerived B).map (scalarApproximation f N)=
    (toDerived B).map (scalarApproximation f M) ≫ (toDerived B).map g := by
  let F := extendScalars f
  let Q := toDerived B
  have he := extension_map_eq_of_homotopic f hf (scalarReplacement_projective f M)
    (scalarReplacementMap_naturality f g)
  change Q.map (F.map (scalarReplacementTransition f g ≫ scalarReplacementMap f N))=
    Q.map (F.map (scalarReplacementMap f M ≫ (restrictScalars f).map g)) at he
  have he₂ : Q.map (F.map (scalarReplacementTransition f g)) ≫ Q.map (F.map (scalarReplacementMap f N))=
      Q.map (F.map (scalarReplacementMap f M)) ≫ Q.map (F.map ((restrictScalars f).map g)) := by
    simpa only [CategoryTheory.Functor.map_comp] using he
  have hε := congrArg (fun z => Q.map z) (extensionCounit_naturality f g)
  change Q.map (F.map ((restrictScalars f).map g) ≫ extensionCounit f N)=
    Q.map (extensionCounit f M ≫ g) at hε
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp] at hε
  change Q.map (F.map (scalarReplacementTransition f g)) ≫
      Q.map (F.map (scalarReplacementMap f N) ≫ extensionCounit f N)=
    Q.map (F.map (scalarReplacementMap f M) ≫ extensionCounit f M) ≫ Q.map g
  simp only [CategoryTheory.Functor.map_comp,Category.assoc]
  rw [← Category.assoc,he₂,Category.assoc,hε]

def strictScalarApproximationIso (f : A ⟶ B) (hf : QuasiIso f.hom) :
    (restrictScalars f ⋙ strictToHomotopyDerived A) ⋙ derivedExtension f hf ≅ toDerived B :=
  NatIso.ofComponents (fun N => by
    letI : IsIso ((toDerived B).map (scalarApproximation f N)) :=
      (toDerived_map_isIso_iff B _).2 (scalarApproximation_quasiIso f hf N)
    exact asIso ((toDerived B).map (scalarApproximation f N))) (by
    intro M N g
    exact scalarApproximation_naturality f hf g)

def derivedExtensionCounitIso (f : A ⟶ B) (hf : QuasiIso f.hom) :
    restrictionToHomotopyDerived f ⋙ derivedExtension f hf ≅ 𝟭 (Derived B) :=
  Localization.liftNatIso (toDerived B) (quasiIsomorphisms B)
    (toDerived B ⋙ (restrictionToHomotopyDerived f ⋙ derivedExtension f hf)) (toDerived B ⋙ 𝟭 _)
    (restrictionToHomotopyDerived f ⋙ derivedExtension f hf) (𝟭 _)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (strictRestrictionFactors f) (derivedExtension f hf) ≪≫
      strictScalarApproximationIso f hf ≪≫ (Functor.rightUnitor _).symm)

def quasiIsoDerivedEquivalence (f : A ⟶ B) (hf : QuasiIso f.hom) : Derived B ≌ HomotopyDerived A :=
  CategoryTheory.Equivalence.mk (restrictionToHomotopyDerived f) (derivedExtension f hf)
    (derivedExtensionCounitIso f hf).symm (derivedExtensionUnitIso f hf)

def quasiIsoStrictDerivedEquivalence (f : A ⟶ B) (hf : QuasiIso f.hom) : Derived B ≌ Derived A :=
  (quasiIsoDerivedEquivalence f hf).trans (derivedEquivalence A).symm

end
end MaoLuScalar
