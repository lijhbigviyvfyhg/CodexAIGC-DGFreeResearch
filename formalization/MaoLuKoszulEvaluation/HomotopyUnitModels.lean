import MaoLuKoszulEvaluation.RegularHomUnit

namespace MaoLuKoszulEvaluation
open CategoryTheory DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def strictTensorHomHomotopyUnit (P : Bimod B A) :
    𝟭 (ModuleHomotopyCategory A) ⟶ bimoduleTensorHomotopy P ⋙ bimoduleHomHomotopy P where
  app M := (toModuleHomotopy A).map ((bimoduleTensorHomAdjunction P).unit.app M.as)
  naturality := by
    rintro ⟨M⟩ ⟨N⟩ f
    obtain ⟨f,rfl⟩ := (toModuleHomotopy A).map_surjective f
    change (toModuleHomotopy A).map f ≫
      (toModuleHomotopy A).map ((bimoduleTensorHomAdjunction P).unit.app N) =
      (toModuleHomotopy A).map ((bimoduleTensorHomAdjunction P).unit.app M) ≫
      (toModuleHomotopy A).map ((bimoduleHomModuleFunctor P).map ((bimoduleTensorModuleFunctor P).map f))
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (toModuleHomotopy A).map ((bimoduleTensorHomAdjunction P).unit.naturality f)

def strictTensorHomHomotopyCounit (P : Bimod B A) :
    bimoduleHomHomotopy P ⋙ bimoduleTensorHomotopy P ⟶ 𝟭 (ModuleHomotopyCategory B) where
  app M := (toModuleHomotopy B).map ((bimoduleTensorHomAdjunction P).counit.app M.as)
  naturality := by
    rintro ⟨M⟩ ⟨N⟩ f
    obtain ⟨f,rfl⟩ := (toModuleHomotopy B).map_surjective f
    change (toModuleHomotopy B).map ((bimoduleTensorModuleFunctor P).map
      ((bimoduleHomModuleFunctor P).map f)) ≫
      (toModuleHomotopy B).map ((bimoduleTensorHomAdjunction P).counit.app N) =
      (toModuleHomotopy B).map ((bimoduleTensorHomAdjunction P).counit.app M) ≫
      (toModuleHomotopy B).map f
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (toModuleHomotopy B).map ((bimoduleTensorHomAdjunction P).counit.naturality f)

/-- A second adjunction on the same homotopy functors, whose canonical unit
and counit explicitly compute the strict maps. Uniqueness will compare it
with the existing enriched Hom adjunction. -/
def strictTensorHomHomotopyAdjunction (P : Bimod B A) :
    bimoduleTensorHomotopy P ⊣ bimoduleHomHomotopy P where
  unit := strictTensorHomHomotopyUnit P
  counit := strictTensorHomHomotopyCounit P
  left_triangle_components := by
    rintro ⟨M⟩
    change (toModuleHomotopy B).map ((bimoduleTensorModuleFunctor P).map
      ((bimoduleTensorHomAdjunction P).unit.app M)) ≫
      (toModuleHomotopy B).map ((bimoduleTensorHomAdjunction P).counit.app
        ((bimoduleTensorModuleFunctor P).obj M)) = (toModuleHomotopy B).map (𝟙 _)
    rw [← Functor.map_comp, (bimoduleTensorHomAdjunction P).left_triangle_components]
    rfl
  right_triangle_components := by
    rintro ⟨M⟩
    change (toModuleHomotopy A).map ((bimoduleTensorHomAdjunction P).unit.app
      ((bimoduleHomModuleFunctor P).obj M)) ≫
      (toModuleHomotopy A).map ((bimoduleHomModuleFunctor P).map
        ((bimoduleTensorHomAdjunction P).counit.app M)) = (toModuleHomotopy A).map (𝟙 _)
    rw [← Functor.map_comp, (bimoduleTensorHomAdjunction P).right_triangle_components]
    rfl

def strictModelDerivedAdjunction (P : Bimod B A) : derivedBimoduleTensor P ⊣ derivedBimoduleHom P :=
  ((projectiveDerivedSectionAdjunction A).comp
    ((strictTensorHomHomotopyAdjunction P).comp (injectiveDerivedSectionAdjunction B))).ofNatIsoRight
      (Functor.associator _ _ _)

theorem homotopyUnits_isIso_iff (P : Bimod B A) (M : ModuleHomotopyCategory A) :
    IsIso ((homotopyToDerived A).map ((strictTensorHomHomotopyAdjunction P).unit.app M)) ↔
      IsIso ((homotopyToDerived A).map ((bimoduleTensorHomotopyAdjunction P).unit.app M)) := by
  let e := Adjunction.rightAdjointUniq (strictTensorHomHomotopyAdjunction P)
    (bimoduleTensorHomotopyAdjunction P)
  have he := Adjunction.unit_rightAdjointUniq_hom_app
    (strictTensorHomHomotopyAdjunction P) (bimoduleTensorHomotopyAdjunction P) M
  constructor
  · intro h
    letI := h
    rw [← he, Functor.map_comp]
    infer_instance
  · intro h
    letI := h
    exact IsIso.of_isIso_fac_right (by rw [← Functor.map_comp, he])

end
end MaoLuKoszulEvaluation
