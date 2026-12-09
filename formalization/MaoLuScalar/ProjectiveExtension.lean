import MaoLuScalar.ScalarUnit

namespace MaoLuScalar
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def homotopyRep {C : DGAlgebra.Algebra R} {P N : ModuleHomotopyCategory C} (g : P ⟶ N) :
    P.as ⟶ N.as := Classical.choose ((toModuleHomotopy C).map_surjective g)

theorem homotopyRep_spec {C : DGAlgebra.Algebra R} {P N : ModuleHomotopyCategory C} (g : P ⟶ N) :
    (toModuleHomotopy C).map (homotopyRep g)=g :=
  Classical.choose_spec ((toModuleHomotopy C).map_surjective g)

theorem extension_map_eq_of_homotopic (f : A ⟶ B) (hf : QuasiIso f.hom)
    {P N : LeftModule A} (hP : IsKProjective P) {g h : P ⟶ N} (hh : ModuleHomotopic g h) :
    (toDerived B).map (extendMap f g)=(toDerived B).map (extendMap f h) := by
  let F := extendScalars f ⋙ toDerived B
  have hp : IsQuasiIso (extendMap f (moduleCylinderπ P)) :=
    extendMap_quasiIso f hf _ (MaoLuDerivedTensor.projective_moduleCylinder P hP) hP
      (moduleCylinderπ_quasiIso P)
  letI : IsIso (F.map (moduleCylinderπ P)) := (toDerived_map_isIso_iff B _).2 hp
  letI : Mono (F.map (moduleCylinderπ P)) := IsIso.mono_of_iso _
  have hi : F.map (moduleCylinderι₀ P)=F.map (moduleCylinderι₁ P) := by
    apply (cancel_mono (F.map (moduleCylinderπ P))).1
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,
      moduleCylinderι₀_π,moduleCylinderι₁_π]
  obtain ⟨v,hv₀,hv₁⟩ := hh.cylinder_desc
  change F.map g=F.map h
  rw [← hv₀,← hv₁,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,hi]

def projectiveExtension (f : A ⟶ B) (hf : QuasiIso f.hom) : KProjectiveCategory A ⥤ Derived B where
  obj P := (toDerived B).obj (extendObj f P.obj.as)
  map g := (toDerived B).map (extendMap f (homotopyRep g))
  map_id P := by
    have hh : ModuleHomotopic (homotopyRep (𝟙 P.obj)) (𝟙 P.obj.as) := by
      apply (toModuleHomotopy_map_eq_iff _ _ _).1
      rw [homotopyRep_spec,CategoryTheory.Functor.map_id]
      rfl
    have he := extension_map_eq_of_homotopic f hf ((isKProjective_iff _).2 P.property) hh
    change (toDerived B).map ((extendScalars f).map (homotopyRep (𝟙 P.obj)))=_
    change (toDerived B).map ((extendScalars f).map (homotopyRep (𝟙 P.obj)))=
      (toDerived B).map ((extendScalars f).map (𝟙 P.obj.as)) at he
    simpa only [CategoryTheory.Functor.map_id] using he
  map_comp {P N L} g h := by
    have hh : ModuleHomotopic (homotopyRep (g ≫ h)) (homotopyRep g ≫ homotopyRep h) := by
      apply (toModuleHomotopy_map_eq_iff _ _ _).1
      rw [CategoryTheory.Functor.map_comp,homotopyRep_spec,homotopyRep_spec,homotopyRep_spec]
    have he := extension_map_eq_of_homotopic f hf ((isKProjective_iff _).2 P.property) hh
    change (toDerived B).map ((extendScalars f).map (homotopyRep (g ≫ h)))=
      (toDerived B).map ((extendScalars f).map (homotopyRep g ≫ homotopyRep h)) at he
    simpa only [CategoryTheory.Functor.map_comp] using he

def derivedExtension (f : A ⟶ B) (hf : QuasiIso f.hom) : HomotopyDerived A ⥤ Derived B :=
  (kProjectiveDerivedEquivalenceAll A).inverse ⋙ projectiveExtension f hf

end
end MaoLuScalar
